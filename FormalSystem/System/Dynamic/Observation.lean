import FormalSystem.System.SharedObservation
import FormalSystem.System.Dynamic.Certified

set_option warningAsError true

namespace Holarchy

open CategoryTheory

namespace PartialMatch

variable {S T : Type}

-- The common carrier contains exactly the selected retained pairs.
abbrev Matched (p : PartialMatch S T) :=
  { x : S × T // p.relates x.1 x.2 }

theorem matched_fst_injective (p : PartialMatch S T) :
    Function.Injective (fun x : p.Matched => x.val.1) := by
  intro x y he
  change x.val.1 = y.val.1 at he
  have hy : p.relates x.val.1 y.val.2 := by
    rw [he]
    exact y.property
  exact Subtype.ext (Prod.ext he (p.forward x.property hy))

theorem matched_snd_injective (p : PartialMatch S T) :
    Function.Injective (fun x : p.Matched => x.val.2) := by
  intro x y he
  change x.val.2 = y.val.2 at he
  have hy : p.relates y.val.1 x.val.2 := by
    rw [he]
    exact y.property
  exact Subtype.ext (Prod.ext (p.backward x.property hy) he)

end PartialMatch

namespace RootedStructure.Retention

variable {before after : RootedStructure}

/-- The retained subgraph is a span of injective incidence-preserving
    maps, not an assertion that all before/after vertices are identical.
    No new retained identity is manufactured by behavioral equality. -/
def retainedGraph (k : Retention before after) : IdentifiedGraph where
  Vertex := k.vertex.Matched
  Edge := k.edge.Matched
  source e := ⟨(before.graph.source e.val.1,after.graph.source e.val.2),
    k.source _ _ e.property⟩
  target e := ⟨(before.graph.target e.val.1,after.graph.target e.val.2),
    k.target _ _ e.property⟩

def beforeMap (k : Retention before after) : k.retainedGraph ⟶ before.graph where
  vertex v := v.val.1
  edge e := e.val.1
  mapSource := fun _ => rfl
  mapTarget := fun _ => rfl

def afterMap (k : Retention before after) : k.retainedGraph ⟶ after.graph where
  vertex v := v.val.2
  edge e := e.val.2
  mapSource := fun _ => rfl
  mapTarget := fun _ => rfl

theorem before_vertices (k : Retention before after) :
    Function.Injective k.beforeMap.vertex :=
  k.vertex.matched_fst_injective

theorem after_vertices (k : Retention before after) :
    Function.Injective k.afterMap.vertex :=
  k.vertex.matched_snd_injective

theorem before_edges (k : Retention before after) :
    Function.Injective k.beforeMap.edge :=
  k.edge.matched_fst_injective

theorem after_edges (k : Retention before after) :
    Function.Injective k.afterMap.edge :=
  k.edge.matched_snd_injective

theorem retained_acyclic (k : Retention before after) : k.retainedGraph.Acyclic :=
  k.beforeMap.acyclic_of_target before.acyclic

def retainedRoot (k : Retention before after) : k.retainedGraph.Vertex :=
  ⟨(before.root,after.root),k.root⟩

def ObservationsAgree (k : Retention before after) {V : Type}
    (old : before.graph.Vertex → V) (new : after.graph.Vertex → V) : Prop :=
  ∀ v w, k.vertex.relates v w → old v = new w

-- Agreement is exactly equality of the restrictions to the common
-- carrier. It does not impose equality on added or removed vertices.
theorem agreement_iff_restrictions (k : Retention before after) {V : Type}
    (old : before.graph.Vertex → V) (new : after.graph.Vertex → V) :
    k.ObservationsAgree old new ↔
      (fun v : k.retainedGraph.Vertex => old (k.beforeMap.vertex v)) =
      (fun v : k.retainedGraph.Vertex => new (k.afterMap.vertex v)) := by
  constructor
  · intro h
    funext v
    exact h v.val.1 v.val.2 v.property
  · intro h v w hv
    exact congrFun h ⟨(v,w),hv⟩

end RootedStructure.Retention

namespace CertifiedFamily

variable {G A R V : Type}

/-- A view at each configuration. The existing VertexView obligations
    connect concrete and public state without changing structural identity. -/
abbrev ViewFamily (F : CertifiedFamily G A R) (V : Type) :=
  (g : G) → CertifiedSystem.VertexView (F.component g) V

def retainedInterface (F : CertifiedFamily G A R) (V : Type)
    (g h : G) (r : R) (allowed : F.allowed g r h) : ObservedSystem A V :=
  ObservedSystem.observationInterface A V (F.retention g h r allowed).retainedGraph

def innerBefore (F : CertifiedFamily G A R) (views : F.ViewFamily V)
    (g h : G) (r : R) (allowed : F.allowed g r h) :
    F.retainedInterface V g h r allowed ⟶ (views g).concreteObserved :=
  ObservedSystem.restrictObservations (F.retention g h r allowed).beforeMap

def innerAfter (F : CertifiedFamily G A R) (views : F.ViewFamily V)
    (g h : G) (r : R) (allowed : F.allowed g r h) :
    F.retainedInterface V g h r allowed ⟶ (views h).concreteObserved :=
  ObservedSystem.restrictObservations (F.retention g h r allowed).afterMap

def outerBefore (F : CertifiedFamily G A R) (views : F.ViewFamily V)
    (g h : G) (r : R) (allowed : F.allowed g r h) :
    F.retainedInterface V g h r allowed ⟶ (views g).publicObserved :=
  ObservedSystem.restrictObservations (F.retention g h r allowed).beforeMap

def outerAfter (F : CertifiedFamily G A R) (views : F.ViewFamily V)
    (g h : G) (r : R) (allowed : F.allowed g r h) :
    F.retainedInterface V g h r allowed ⟶ (views h).publicObserved :=
  ObservedSystem.restrictObservations (F.retention g h r allowed).afterMap

-- These are comparisons across time at an actual cutover, not a
-- synchronized execution of the old and new configurations.
def PreservesInner (F : CertifiedFamily G A R) (views : F.ViewFamily V)
    (g h : G) (r : R) (s : F.Inner g) (t : F.Inner h) : Prop :=
  ∀ allowed : F.allowed g r h, (F.retention g h r allowed).ObservationsAgree
    (fun v => (views g).inner v s) (fun v => (views h).inner v t)

def PreservesOuter (F : CertifiedFamily G A R) (views : F.ViewFamily V)
    (g h : G) (r : R) (s : F.Outer g) (t : F.Outer h) : Prop :=
  ∀ allowed : F.allowed g r h, (F.retention g h r allowed).ObservationsAgree
    (fun v => (views g).outer v s) (fun v => (views h).outer v t)

theorem inner_agreement_iff (F : CertifiedFamily G A R) (views : F.ViewFamily V)
    (g h : G) (r : R) (s : F.Inner g) (t : F.Inner h) :
    F.PreservesInner views g h r s t ↔
      ∀ allowed : F.allowed g r h,
        (F.innerBefore views g h r allowed).restriction.state s =
          (F.innerAfter views g h r allowed).restriction.state t := by
  constructor
  · intro hp allowed
    exact ((F.retention g h r allowed).agreement_iff_restrictions
      (fun v => (views g).inner v s) (fun v => (views h).inner v t)).mp (hp allowed)
  · intro hp allowed
    exact ((F.retention g h r allowed).agreement_iff_restrictions
      (fun v => (views g).inner v s) (fun v => (views h).inner v t)).mpr (hp allowed)

theorem outer_agreement_iff (F : CertifiedFamily G A R) (views : F.ViewFamily V)
    (g h : G) (r : R) (s : F.Outer g) (t : F.Outer h) :
    F.PreservesOuter views g h r s t ↔
      ∀ allowed : F.allowed g r h,
        (F.outerBefore views g h r allowed).restriction.state s =
          (F.outerAfter views g h r allowed).restriction.state t := by
  constructor
  · intro hp allowed
    exact ((F.retention g h r allowed).agreement_iff_restrictions
      (fun v => (views g).outer v s) (fun v => (views h).outer v t)).mp (hp allowed)
  · intro hp allowed
    exact ((F.retention g h r allowed).agreement_iff_restrictions
      (fun v => (views g).outer v s) (fun v => (views h).outer v t)).mpr (hp allowed)

-- Preservation of the selected retained observations is reflected as
-- well as preserved by the certified abstraction. This does not imply
-- equality of complete concrete states.
theorem preservation_iff (F : CertifiedFamily G A R) (views : F.ViewFamily V)
    (g h : G) (r : R) (s : F.Inner g) (t : F.Inner h) :
    F.PreservesInner views g h r s t ↔
      F.PreservesOuter views g h r ((F.component g).project s)
        ((F.component h).project t) := by
  constructor
  · intro hi allowed v w hv
    exact ((views g).preserves v s).symm.trans
      ((hi allowed v w hv).trans ((views h).preserves w t))
  · intro ho allowed v w hv
    exact ((views g).preserves v s).trans
      ((ho allowed v w hv).trans ((views h).preserves w t).symm)

-- Policy refinement: keep the original structural edits and initial
-- states, but accept only transfers preserving the selected observations.
-- Rejection of a migration is not evidence of an alternative migration.
def restrictObserved (F : CertifiedFamily G A R) (views : F.ViewFamily V) :
    CertifiedFamily G A R where
  component := F.component
  initial := F.initial
  allowed := F.allowed
  retention := F.retention
  transfer g h r s t := F.transfer g h r s t ∧ F.PreservesInner views g h r s t
  publicTransfer g h r s t := F.publicTransfer g h r s t ∧ F.PreservesOuter views g h r s t
  transferSound g h r s t allowed ht :=
    ⟨F.transferSound g h r s t allowed ht.1,(F.preservation_iff views g h r s t).mp ht.2⟩

theorem restricted_change_iff (F : CertifiedFamily G A R) (views : F.ViewFamily V)
    (g h : G) (r : R) (s : F.Inner g) (t : F.Inner h) :
    (F.restrictObserved views).concrete.toLTS.step ⟨g,s⟩ (.inr r) ⟨h,t⟩ ↔
      F.allowed g r h ∧ F.transfer g h r s t ∧ F.PreservesInner views g h r s t :=
  Iff.rfl

theorem restricted_concrete_simulation (F : CertifiedFamily G A R) (views : F.ViewFamily V) :
    LTS.Simulation (F.restrictObserved views).concrete.toLTS F.concrete.toLTS
      (fun x y => x = y) := by
  constructor
  · intro x hx
    exact ⟨x,hx,rfl⟩
  · intro x y a z he hs
    subst y
    refine ⟨z,?_,rfl⟩
    cases a with
    | inl _ => exact hs
    | inr _ => exact ⟨hs.1,hs.2.1⟩

theorem restricted_public_simulation (F : CertifiedFamily G A R) (views : F.ViewFamily V) :
    LTS.Simulation (F.restrictObserved views).public.toLTS F.public.toLTS
      (fun x y => x = y) := by
  constructor
  · intro x hx
    exact ⟨x,hx,rfl⟩
  · intro x y a z he hs
    subst y
    refine ⟨z,?_,rfl⟩
    cases a with
    | inl _ => exact hs
    | inr _ => exact ⟨hs.1,hs.2.1⟩

theorem restricted_trace_refines (F : CertifiedFamily G A R) (views : F.ViewFamily V) :
    (F.restrictObserved views).concrete.toLTS.TraceRefines F.concrete.toLTS ∧
      (F.restrictObserved views).public.toLTS.TraceRefines F.public.toLTS :=
  ⟨(F.restricted_concrete_simulation views).trace_refines,
    (F.restricted_public_simulation views).trace_refines⟩

end CertifiedFamily
end Holarchy

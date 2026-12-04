import FormalSystem.Semantics.Behavior

set_option warningAsError true

namespace Holarchy
namespace LTS

variable {S T U V K A : Type}

/-- Restrict the state carrier itself, rather than adding a predicate which
    could silently fail at an intermediate point in a run. -/
def restrictStates (b : LTS S A) (p : S → Prop) : LTS (Subtype p) A where
  initial := fun x => b.initial x.val
  step := fun x a y => b.step x.val a y.val

theorem restrict_simulation (b : LTS S A) (p : S → Prop) :
    Simulation (b.restrictStates p) b (fun x s => x.val = s) := by
  constructor
  · intro x hx
    exact ⟨x.val,hx,rfl⟩
  · intro x s a y eq hs
    subst s
    exact ⟨y.val,hs,rfl⟩

theorem restrict_trace_refines (b : LTS S A) (p : S → Prop) :
    (b.restrictStates p).TraceRefines b :=
  (restrict_simulation b p).trace_refines

-- Every intermediate state, not just the two endpoints, must be admissible.
inductive RunsWithin (b : LTS S A) (p : S → Prop) : S → List A → S → Prop where
  | nil {s : S} : p s → RunsWithin b p s [] s
  | cons {s t u : S} {a : A} {w : List A} :
      p s → b.step s a t → RunsWithin b p t w u →
      RunsWithin b p s (a :: w) u

theorem RunsWithin.endpoints {b : LTS S A} {p : S → Prop}
    {s t : S} {w : List A} (h : RunsWithin b p s w t) : p s ∧ p t := by
  induction h with
  | nil hs => exact ⟨hs,hs⟩
  | cons hs _ _ ih => exact ⟨hs,ih.2⟩

theorem runsWithin_append {b : LTS S A} {safe : S → Prop}
    {s t : S} {w : List A} (h : RunsWithin b safe s w t) :
    ∀ {u : S} {v : List A}, RunsWithin b safe t v u →
      RunsWithin b safe s (w ++ v) u := by
  induction h with
  | nil _ =>
    intro u v hv
    exact hv
  | cons hs step _ ih =>
    intro u v hv
    exact RunsWithin.cons hs step (ih hv)

theorem restrict_runs_forget (b : LTS S A) (p : S → Prop)
    {x y : Subtype p} {w : List A} (h : (b.restrictStates p).Runs x w y) :
    RunsWithin b p x.val w y.val := by
  induction h with
  | nil x => exact RunsWithin.nil x.property
  | @cons x _ _ _ _ hs _ ih => exact RunsWithin.cons x.property hs ih

theorem restrict_runs_lift (b : LTS S A) (p : S → Prop)
    {s t : S} {w : List A} (h : RunsWithin b p s w t) :
    ∀ (hs : p s) (ht : p t),
      (b.restrictStates p).Runs ⟨s,hs⟩ w ⟨t,ht⟩ := by
  induction h with
  | nil _ =>
    intro hs ht
    exact Runs.nil _
  | cons _ step tail ih =>
    intro hs ht
    have hmid := tail.endpoints.1
    exact Runs.cons (show (b.restrictStates p).step ⟨_,hs⟩ _ ⟨_,hmid⟩ from step)
      (ih hmid ht)

theorem restrict_trace_iff (b : LTS S A) (p : S → Prop) (w : List A) :
    (b.restrictStates p).FiniteTrace w ↔
      ∃ s t, b.initial s ∧ RunsWithin b p s w t := by
  constructor
  · intro h
    obtain ⟨x,y,hi,hr⟩ := h
    exact ⟨x.val,y.val,hi,restrict_runs_forget b p hr⟩
  · intro h
    obtain ⟨s,t,hi,hr⟩ := h
    exact ⟨⟨s,hr.endpoints.1⟩,⟨t,hr.endpoints.2⟩,hi,
      restrict_runs_lift b p hr _ _⟩

-- If every simulated source state in p matches only target states in q,
-- the ordinary simulation restricts to both subcarriers.
theorem restrict_simulation_map {b : LTS S A} {c : LTS T A}
    {R : S → T → Prop} (h : Simulation b c R)
    (p : S → Prop) (q : T → Prop)
    (pres : ∀ s t, R s t → p s → q t) :
    Simulation (b.restrictStates p) (c.restrictStates q)
      (fun s t => R s.val t.val) := by
  constructor
  · intro x hx
    obtain ⟨t,ht,hr⟩ := h.initialMatch x.val hx
    exact ⟨⟨t,pres x.val t hr x.property⟩,ht,hr⟩
  · intro x y a x' hr hs
    obtain ⟨t,ht,hr'⟩ := h.stepMatch x.val y.val a x'.val hr hs
    exact ⟨⟨t,pres x'.val t hr' x'.property⟩,ht,hr'⟩

/-- A pullback-shaped state carrier: two local views agree on the state
    of the same shared part. The common carrier K is not copied into
    two independently changing states. -/
def SharedCompatible (left : S → K) (right : T → K) (x : S × T) : Prop :=
  left x.1 = right x.2

abbrev SharedState (left : S → K) (right : T → K) :=
  Subtype (SharedCompatible left right)

def sharedProduct (H : A → Prop) (b : LTS S A) (c : LTS T A)
    (left : S → K) (right : T → K) : LTS (SharedState left right) A :=
  (syncProduct H b c).restrictStates (SharedCompatible left right)

theorem shared_trace_iff (H : A → Prop) (b : LTS S A) (c : LTS T A)
    (left : S → K) (right : T → K) (w : List A) :
    (sharedProduct H b c left right).FiniteTrace w ↔
      ∃ x y, (syncProduct H b c).initial x ∧
        RunsWithin (syncProduct H b c) (SharedCompatible left right) x w y :=
  restrict_trace_iff _ _ _

theorem shared_trace_refines (H : A → Prop) (b : LTS S A) (c : LTS T A)
    (left : S → K) (right : T → K) :
    (sharedProduct H b c left right).TraceRefines (syncProduct H b c) :=
  restrict_trace_refines _ _

theorem shared_initial_iff (H : A → Prop) (b : LTS S A) (c : LTS T A)
    (left : S → K) (right : T → K) :
    (∃ x, (sharedProduct H b c left right).initial x) ↔
      ∃ s t, b.initial s ∧ c.initial t ∧ left s = right t := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := h
    exact ⟨x.val.1,x.val.2,hx.1,hx.2,x.property⟩
  · intro h
    obtain ⟨s,t,hs,ht,hk⟩ := h
    exact ⟨⟨(s,t),hk⟩,hs,ht⟩

-- A unilateral step may not change the shared projection.
theorem left_private_step_preserves_shared {left : S → K} {right : T → K}
    {x y : SharedState left right} (h : y.val.2 = x.val.2) :
    left x.val.1 = left y.val.1 := by
  calc
    left x.val.1 = right x.val.2 := x.property
    _ = right y.val.2 := congrArg right h.symm
    _ = left y.val.1 := y.property.symm

theorem right_private_step_preserves_shared {left : S → K} {right : T → K}
    {x y : SharedState left right} (h : y.val.1 = x.val.1) :
    right x.val.2 = right y.val.2 := by
  calc
    right x.val.2 = left x.val.1 := x.property.symm
    _ = left y.val.1 := congrArg left h.symm
    _ = right y.val.2 := y.property

-- Strong simulations can be composed with a shared part only when the
-- relations also preserve the shared observations.
theorem simulation_shared (H : A → Prop)
    {b : LTS S A} {c : LTS T A} {b' : LTS U A} {c' : LTS V A}
    {R : S → U → Prop} {Q : T → V → Prop}
    (h : Simulation b b' R) (k : Simulation c c' Q)
    (left : S → K) (right : T → K) (left' : U → K) (right' : V → K)
    (presLeft : ∀ s u, R s u → left s = left' u)
    (presRight : ∀ t v, Q t v → right t = right' v) :
    Simulation (sharedProduct H b c left right)
      (sharedProduct H b' c' left' right')
      (fun x y => ProdRel R Q x.val y.val) := by
  apply restrict_simulation_map (simulation_sync H h k)
  intro x y hr compatible
  change left' y.1 = right' y.2
  exact (presLeft x.1 y.1 hr.1).symm.trans
    (compatible.trans (presRight x.2 y.2 hr.2))

theorem bisimulation_shared (H : A → Prop)
    {b : LTS S A} {c : LTS T A} {b' : LTS U A} {c' : LTS V A}
    {R : S → U → Prop} {Q : T → V → Prop}
    (h : Bisimulation b b' R) (k : Bisimulation c c' Q)
    (left : S → K) (right : T → K) (left' : U → K) (right' : V → K)
    (presLeft : ∀ s u, R s u → left s = left' u)
    (presRight : ∀ t v, Q t v → right t = right' v) :
    Bisimulation (sharedProduct H b c left right)
      (sharedProduct H b' c' left' right')
      (fun x y => ProdRel R Q x.val y.val) :=
  ⟨simulation_shared H h.forward k.forward left right left' right' presLeft presRight,
    simulation_shared H h.backward k.backward left' right' left right
      (fun u s hr => (presLeft s u hr).symm)
      (fun v t hr => (presRight t v hr).symm)⟩

-- A contract proved for the independent product remains sound for its
-- shared-state restriction. Applicability is a separate obligation.
theorem shared_contract (H : A → Prop) (b : LTS S A) (c : LTS T A)
    (left : S → K) (right : T → K) (contract : Contract (List A))
    (ok : contract.Conforms (syncProduct H b c).FiniteTrace) :
    contract.Conforms (sharedProduct H b c left right).FiniteTrace :=
  trace_contract_of_refinement (shared_trace_refines H b c left right) ok

end LTS
end Holarchy

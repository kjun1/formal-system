import FormalSystem.DynamicObservationBridge
import Mathlib.Logic.Relation

set_option warningAsError true

namespace Holarchy

namespace PartialMatch

variable {S T U V : Type}

theorem ext_relation {p q : PartialMatch S T} (h : p.relates = q.relates) :
    p = q := by
  cases p
  cases q
  cases h
  rfl

-- Reuse the standard relational composition. Both uniqueness
-- properties survive composition, even when either domain is partial.
def compose (p : PartialMatch S T) (q : PartialMatch T U) :
    PartialMatch S U where
  relates := Relation.Comp p.relates q.relates
  forward := by
    intro s u v hu hv
    obtain ⟨t,ht,htu⟩ := hu
    obtain ⟨w,hw,hwv⟩ := hv
    have he := p.forward ht hw
    subst w
    exact q.forward htu hwv
  backward := by
    intro s t u hs ht
    obtain ⟨v,hsv,hvu⟩ := hs
    obtain ⟨w,htw,hwu⟩ := ht
    have he := q.backward hvu hwu
    subst w
    exact p.backward hsv htw

theorem compose_relates (p : PartialMatch S T) (q : PartialMatch T U)
    (s : S) (u : U) :
    (p.compose q).relates s u ↔ ∃ t, p.relates s t ∧ q.relates t u :=
  Iff.rfl

theorem identity_comp (p : PartialMatch S T) :
    (identity S).compose p = p :=
  ext_relation Relation.eq_comp

theorem comp_identity (p : PartialMatch S T) :
    p.compose (identity T) = p :=
  ext_relation Relation.comp_eq

theorem comp_assoc (p : PartialMatch S T) (q : PartialMatch T U)
    (r : PartialMatch U V) :
    (p.compose q).compose r = p.compose (q.compose r) :=
  ext_relation Relation.comp_assoc

-- Once a particular identity has no retained successor, no later
-- composition can supply a continuous identity witness for it.
theorem removed_comp (p : PartialMatch S T) (q : PartialMatch T U)
    {s : S} (h : p.Removed s) : (p.compose q).Removed s := by
  rintro ⟨u,t,ht,_⟩
  exact h ⟨t,ht⟩

theorem added_comp (p : PartialMatch S T) (q : PartialMatch T U)
    {u : U} (h : q.Added u) : (p.compose q).Added u := by
  rintro ⟨s,t,_,ht⟩
  exact h ⟨t,ht⟩

end PartialMatch

namespace RootedStructure.Retention

variable {X Y Z W : RootedStructure}

theorem ext_matches {p q : Retention X Y}
    (hv : p.vertex = q.vertex) (he : p.edge = q.edge) : p = q := by
  cases p
  cases q
  cases hv
  cases he
  rfl

def compose (p : Retention X Y) (q : Retention Y Z) : Retention X Z where
  vertex := p.vertex.compose q.vertex
  edge := p.edge.compose q.edge
  root := ⟨Y.root,p.root,q.root⟩
  source := by
    intro e f h
    obtain ⟨m,hm,hn⟩ := h
    exact ⟨Y.graph.source m,p.source _ _ hm,q.source _ _ hn⟩
  target := by
    intro e f h
    obtain ⟨m,hm,hn⟩ := h
    exact ⟨Y.graph.target m,p.target _ _ hm,q.target _ _ hn⟩

theorem identity_comp (p : Retention X Y) :
    (identity X).compose p = p :=
  ext_matches p.vertex.identity_comp p.edge.identity_comp

theorem comp_identity (p : Retention X Y) :
    p.compose (identity Y) = p :=
  ext_matches p.vertex.comp_identity p.edge.comp_identity

theorem comp_assoc (p : Retention X Y) (q : Retention Y Z)
    (r : Retention Z W) :
    (p.compose q).compose r = p.compose (q.compose r) :=
  ext_matches (p.vertex.comp_assoc q.vertex r.vertex)
    (p.edge.comp_assoc q.edge r.edge)

-- Observations compose along the selected identity witness, not along
-- arbitrary equal values or coincidentally equal endpoint identifiers.
theorem compose_agreement {V : Type} (p : Retention X Y) (q : Retention Y Z)
    {before : X.graph.Vertex → V} {middle : Y.graph.Vertex → V}
    {after : Z.graph.Vertex → V}
    (hp : p.ObservationsAgree before middle)
    (hq : q.ObservationsAgree middle after) :
    (p.compose q).ObservationsAgree before after := by
  intro v w h
  obtain ⟨u,hu,huw⟩ := h
  exact (hp v u hu).trans (hq u w huw)

end RootedStructure.Retention

-- Use a distinct category object wrapper: structural graph maps and
-- retained-identity correspondences have different semantics.
structure RetentionObject where
  topology : RootedStructure

namespace RetentionObject

open CategoryTheory

instance : Category.{0} RetentionObject where
  Hom X Y := RootedStructure.Retention X.topology Y.topology
  id X := RootedStructure.Retention.identity X.topology
  comp p q := p.compose q
  id_comp := RootedStructure.Retention.identity_comp
  comp_id := RootedStructure.Retention.comp_identity
  assoc := RootedStructure.Retention.comp_assoc

end RetentionObject

namespace CertifiedFamily

variable {G A R V : Type}

/-- A finite, concrete sequence of actual cutover witnesses.
    Each step has both a permitted transfer and observation agreement.
    This deliberately excludes ordinary actions, which may change
    observations of retained individuals. The witness is Type-valued
    so its composite retention can be constructed without choice. -/
inductive CutoverChain (F : CertifiedFamily G A R) (views : F.ViewFamily V) :
    DynamicState G F.Inner → DynamicState G F.Inner → Type where
  | nil (x : DynamicState G F.Inner) : CutoverChain F views x x
  | cons {g h : G} {s : F.Inner g} {t : F.Inner h}
      {finish : DynamicState G F.Inner} (r : R)
      (allowed : F.allowed g r h) (moved : F.transfer g h r s t)
      (agrees : F.PreservesInner views g h r s t)
      (tail : CutoverChain F views ⟨h,t⟩ finish) :
      CutoverChain F views ⟨g,s⟩ finish

namespace CutoverChain

variable {F : CertifiedFamily G A R} {views : F.ViewFamily V}
def labels : {x y : DynamicState G F.Inner} →
    CutoverChain F views x y → List (Sum A R)
  | _, _, .nil _ => []
  | _, _, .cons r _ _ _ tail => .inr r :: labels tail

def combined : {x y : DynamicState G F.Inner} →
    CutoverChain F views x y →
      RootedStructure.Retention (F.component x.1).topology (F.component y.1).topology
  | _, _, .nil x => RootedStructure.Retention.identity (F.component x.1).topology
  | _, _, .cons r allowed _ _ tail =>
    (F.retention _ _ r allowed).compose (combined tail)

variable {x y : DynamicState G F.Inner}

theorem run (path : CutoverChain F views x y) :
    (F.restrictObserved views).concrete.toLTS.Runs x path.labels y := by
  induction path with
  | nil x => exact LTS.Runs.nil x
  | @cons g h s t _ r allowed moved agrees _ ih =>
    have step := (F.restricted_change_iff views g h r s t).mpr
      ⟨allowed,moved,agrees⟩
    exact LTS.Runs.cons step ih

theorem agreement (path : CutoverChain F views x y) :
    path.combined.ObservationsAgree
      (fun v => (views x.1).inner v x.2) (fun v => (views y.1).inner v y.2) := by
  induction path with
  | nil x =>
    intro v w hv
    change v = w at hv
    subst w
    rfl
  | cons r allowed _ agrees _ ih =>
    exact RootedStructure.Retention.compose_agreement
      (F.retention _ _ r allowed) _ (agrees allowed) ih

theorem public_agreement (path : CutoverChain F views x y) :
    path.combined.ObservationsAgree
      (fun v => (views x.1).outer v ((F.component x.1).project x.2))
      (fun v => (views y.1).outer v ((F.component y.1).project y.2)) := by
  intro v w hw
  exact ((views x.1).preserves v x.2).symm.trans
    ((path.agreement v w hw).trans ((views y.1).preserves w y.2))

theorem root_preserved (path : CutoverChain F views x y) :
    (views x.1).inner (F.component x.1).topology.root x.2 =
      (views y.1).inner (F.component y.1).topology.root y.2 :=
  path.agreement _ _ path.combined.root

end CutoverChain
end CertifiedFamily
end Holarchy

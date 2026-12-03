import FormalSystem.RootedComposition
import Mathlib.Logic.Relation

set_option warningAsError true

namespace Holarchy

-- A partial bijective correspondence; unmatched source and target
-- elements represent removal and addition, respectively.
structure PartialMatch (S T : Type) where
  relates : S → T → Prop
  forward : ∀ {s t u}, relates s t → relates s u → t = u
  backward : ∀ {s t u}, relates s u → relates t u → s = t

namespace PartialMatch

variable {S T U V : Type}

def identity (S : Type) : PartialMatch S S where
  relates := Eq
  forward := fun h k => h.symm.trans k
  backward := fun h k => h.trans k.symm

def Removed (p : PartialMatch S T) (s : S) : Prop :=
  ¬ ∃ t, p.relates s t

def Added (p : PartialMatch S T) (t : T) : Prop :=
  ¬ ∃ s, p.relates s t

inductive SumRel (p : PartialMatch S T) (q : PartialMatch U V) :
    Sum S U → Sum T V → Prop where
  | left {s t} : p.relates s t → SumRel p q (.inl s) (.inl t)
  | right {u v} : q.relates u v → SumRel p q (.inr u) (.inr v)

def sum (p : PartialMatch S T) (q : PartialMatch U V) :
    PartialMatch (Sum S U) (Sum T V) where
  relates := SumRel p q
  forward := by
    intro s t u h k
    cases h with
    | left h =>
      cases k with
      | left k => exact congrArg Sum.inl (p.forward h k)
    | right h =>
      cases k with
      | right k => exact congrArg Sum.inr (q.forward h k)
  backward := by
    intro s t u h k
    cases h with
    | left h =>
      cases k with
      | left k => exact congrArg Sum.inl (p.backward h k)
    | right h =>
      cases k with
      | right k => exact congrArg Sum.inr (q.backward h k)

inductive OptionRel (p : PartialMatch S T) : Option S → Option T → Prop where
  | none : OptionRel p none none
  | some {s t} : p.relates s t → OptionRel p (some s) (some t)

def option (p : PartialMatch S T) : PartialMatch (Option S) (Option T) where
  relates := OptionRel p
  forward := by
    intro s t u h k
    cases h with
    | none => cases k; rfl
    | some h =>
      cases k with
      | some k => exact congrArg some (p.forward h k)
  backward := by
    intro s t u h k
    cases h with
    | none => cases k; rfl
    | some h =>
      cases k with
      | some k => exact congrArg some (p.backward h k)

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

end PartialMatch

namespace RootedStructure

-- The parent Individual persists across the change. A retained edge
-- must have both endpoints retained; other edges may be added/removed.
-- The correspondence records the selected identity policy; it does not
-- independently establish the identity of real-world objects.
structure Retention (before after : RootedStructure) where
  vertex : PartialMatch before.graph.Vertex after.graph.Vertex
  edge : PartialMatch before.graph.Edge after.graph.Edge
  root : vertex.relates before.root after.root
  source : ∀ e e', edge.relates e e' →
    vertex.relates (before.graph.source e) (after.graph.source e')
  target : ∀ e e', edge.relates e e' →
    vertex.relates (before.graph.target e) (after.graph.target e')

namespace Retention

def identity (s : RootedStructure) : Retention s s where
  vertex := PartialMatch.identity _
  edge := PartialMatch.identity _
  root := rfl
  source := fun _ _ h => congrArg s.graph.source h
  target := fun _ _ h => congrArg s.graph.target h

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

-- Child identities and parent attachment edges are kept separate.
-- The two child retention maps determine the combined map.
def combine {L L' R R' : RootedStructure}
    (l : Retention L L') (r : Retention R R') :
    Retention (RootedStructure.combine L R) (RootedStructure.combine L' R') where
  vertex := (l.vertex.sum r.vertex).option
  edge := (l.edge.sum r.edge).sum (PartialMatch.identity Bool)
  root := PartialMatch.OptionRel.none
  source := by
    intro e e' h
    change PartialMatch.SumRel (l.edge.sum r.edge) (PartialMatch.identity Bool) e e' at h
    cases h with
    | left h =>
      change PartialMatch.SumRel l.edge r.edge _ _ at h
      cases h with
      | left h => exact PartialMatch.OptionRel.some (PartialMatch.SumRel.left (l.source _ _ h))
      | right h => exact PartialMatch.OptionRel.some (PartialMatch.SumRel.right (r.source _ _ h))
    | right h =>
      change _ = _ at h
      cases h
      rename_i b
      cases b
      · exact PartialMatch.OptionRel.some (PartialMatch.SumRel.left l.root)
      · exact PartialMatch.OptionRel.some (PartialMatch.SumRel.right r.root)
  target := by
    intro e e' h
    change PartialMatch.SumRel (l.edge.sum r.edge) (PartialMatch.identity Bool) e e' at h
    cases h with
    | left h =>
      change PartialMatch.SumRel l.edge r.edge _ _ at h
      cases h with
      | left h => exact PartialMatch.OptionRel.some (PartialMatch.SumRel.left (l.target _ _ h))
      | right h => exact PartialMatch.OptionRel.some (PartialMatch.SumRel.right (r.target _ _ h))
    | right _ => exact PartialMatch.OptionRel.none

theorem combine_left_vertex {L L' R R' : RootedStructure}
    (l : Retention L L') (r : Retention R R')
    {a : L.graph.Vertex} {b : L'.graph.Vertex} (h : l.vertex.relates a b) :
    (l.combine r).vertex.relates ((leftChild L R).vertex a) ((leftChild L' R').vertex b) :=
  PartialMatch.OptionRel.some (PartialMatch.SumRel.left h)

theorem combine_right_vertex {L L' R R' : RootedStructure}
    (l : Retention L L') (r : Retention R R')
    {a : R.graph.Vertex} {b : R'.graph.Vertex} (h : r.vertex.relates a b) :
    (l.combine r).vertex.relates ((rightChild L R).vertex a) ((rightChild L' R').vertex b) :=
  PartialMatch.OptionRel.some (PartialMatch.SumRel.right h)

end Retention
end RootedStructure
end Holarchy

import FormalSystem.Structure.Graph
import FormalSystem.Foundation.Gluing
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackCone

set_option warningAsError true

namespace Holarchy

open CategoryTheory CategoryTheory.Limits

namespace IdentifiedGraph

open CarrierGluing

variable {C L R : IdentifiedGraph}

-- Glue vertex identities and edge identities separately; source and
-- target descend because both span maps preserve incidence.
def gluedSource (f : C ⟶ L) (g : C ⟶ R) :
    Carrier f.edge g.edge → Carrier f.vertex g.vertex :=
  descend f.edge g.edge
    (fun e => left f.vertex g.vertex (L.source e))
    (fun e => right f.vertex g.vertex (R.source e))
    (fun e =>
      (congrArg (left f.vertex g.vertex) (f.mapSource e)).trans
        ((agree f.vertex g.vertex (C.source e)).trans
          (congrArg (right f.vertex g.vertex) (g.mapSource e).symm)))

def gluedTarget (f : C ⟶ L) (g : C ⟶ R) :
    Carrier f.edge g.edge → Carrier f.vertex g.vertex :=
  descend f.edge g.edge
    (fun e => left f.vertex g.vertex (L.target e))
    (fun e => right f.vertex g.vertex (R.target e))
    (fun e =>
      (congrArg (left f.vertex g.vertex) (f.mapTarget e)).trans
        ((agree f.vertex g.vertex (C.target e)).trans
          (congrArg (right f.vertex g.vertex) (g.mapTarget e).symm)))

def glue (f : C ⟶ L) (g : C ⟶ R) : IdentifiedGraph where
  Vertex := Carrier f.vertex g.vertex
  Edge := Carrier f.edge g.edge
  source := gluedSource f g
  target := gluedTarget f g

def inLeft (f : C ⟶ L) (g : C ⟶ R) : L ⟶ glue f g where
  vertex := left f.vertex g.vertex
  edge := left f.edge g.edge
  mapSource := fun _ => rfl
  mapTarget := fun _ => rfl

def inRight (f : C ⟶ L) (g : C ⟶ R) : R ⟶ glue f g where
  vertex := right f.vertex g.vertex
  edge := right f.edge g.edge
  mapSource := fun _ => rfl
  mapTarget := fun _ => rfl

theorem span_commutes (f : C ⟶ L) (g : C ⟶ R) :
    f ≫ inLeft f g = g ≫ inRight f g := by
  apply Hom.ext_maps
  · funext v
    exact agree f.vertex g.vertex v
  · funext e
    exact agree f.edge g.edge e

def cocone (f : C ⟶ L) (g : C ⟶ R) : PushoutCocone f g :=
  PushoutCocone.mk (inLeft f g) (inRight f g) (span_commutes f g)

def descendGraph (f : C ⟶ L) (g : C ⟶ R)
    (c : PushoutCocone f g) : glue f g ⟶ c.pt where
  vertex := descend f.vertex g.vertex c.inl.vertex c.inr.vertex
    (fun v => congrArg (fun h : C ⟶ c.pt => h.vertex v) c.condition)
  edge := descend f.edge g.edge c.inl.edge c.inr.edge
    (fun e => congrArg (fun h : C ⟶ c.pt => h.edge e) c.condition)
  mapSource := by
    intro e
    refine Quot.inductionOn e ?_
    intro x
    cases x with
    | inl l => exact c.inl.mapSource l
    | inr r => exact c.inr.mapSource r
  mapTarget := by
    intro e
    refine Quot.inductionOn e ?_
    intro x
    cases x with
    | inl l => exact c.inl.mapTarget l
    | inr r => exact c.inr.mapTarget r

-- Universal property in the category of identified directed multigraphs.
-- It is not a colimit theorem for all of ModelOver.
def glueIsColimit (f : C ⟶ L) (g : C ⟶ R) : IsColimit (cocone f g) := by
  unfold cocone
  refine PushoutCocone.IsColimit.mk (span_commutes f g) (descendGraph f g) ?_ ?_ ?_
  · intro c
    apply Hom.ext_maps <;> rfl
  · intro c
    apply Hom.ext_maps <;> rfl
  · intro c h hl hr
    apply Hom.ext_maps
    · exact descend_unique f.vertex g.vertex c.inl.vertex c.inr.vertex
        (fun v => congrArg (fun k : C ⟶ c.pt => k.vertex v) c.condition) h.vertex
        (fun v => congrArg (fun k : L ⟶ c.pt => k.vertex v) hl)
        (fun v => congrArg (fun k : R ⟶ c.pt => k.vertex v) hr)
    · exact descend_unique f.edge g.edge c.inl.edge c.inr.edge
        (fun e => congrArg (fun k : C ⟶ c.pt => k.edge e) c.condition) h.edge
        (fun e => congrArg (fun k : L ⟶ c.pt => k.edge e) hl)
        (fun e => congrArg (fun k : R ⟶ c.pt => k.edge e) hr)

-- A shared ranking is a sufficient certificate of non-cyclic gluing.
-- Separate rankings need not agree on the overlap.
def gluedRank (f : C ⟶ L) (g : C ⟶ R)
    (p : L.Vertex → Nat) (q : R.Vertex → Nat)
    (compat : ∀ v, p (f.vertex v) = q (g.vertex v)) : (glue f g).Vertex → Nat :=
  descend f.vertex g.vertex p q compat

theorem glue_acyclic_of_rank (f : C ⟶ L) (g : C ⟶ R)
    (p : L.Vertex → Nat) (q : R.Vertex → Nat)
    (compat : ∀ v, p (f.vertex v) = q (g.vertex v))
    (hl : ∀ e, p (L.source e) < p (L.target e))
    (hr : ∀ e, q (R.source e) < q (R.target e)) :
    (glue f g).Acyclic := by
  apply rank_acyclic (glue f g) (gluedRank f g p q compat)
  intro e
  refine Quot.inductionOn e ?_
  intro x
  cases x with
  | inl l => exact hl l
  | inr r => exact hr r

end IdentifiedGraph

end Holarchy

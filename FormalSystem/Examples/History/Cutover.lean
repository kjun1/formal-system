import FormalSystem.RetentionComposition
import FormalSystem.Examples.System.Dynamic.Observation

set_option warningAsError true

namespace Holarchy
namespace DynamicCertifiedExamples

open CertifiedFamily RecursiveExamples

-- Extend the existing root-retaining example with the reverse cutover.
-- The value stays at the root; every child removed during shrinking
-- is newly added on expansion, even at the same structural position.
def roundTripFamily : CertifiedFamily Bool Bool Unit where
  component := configuration
  initial g s := g = true ∧ value g s = 5
  allowed g _ h := g ≠ h
  retention g h _ _ := retainRoot (topology g) (topology h)
  transfer g h _ s t := value h t = value g s
  publicTransfer g h _ s t := value h t = value g s
  transferSound := fun _ _ _ _ _ _ h => h

def roundTripViews : roundTripFamily.ViewFamily Nat :=
  fun g =>
    { inner := fun _ s => value g s
      outer := fun _ s => value g s
      preserves := fun _ _ => rfl }

def high : DynamicState Bool roundTripFamily.Inner := ⟨true,(5,())⟩
def low : DynamicState Bool roundTripFamily.Inner := ⟨false,(5 : Nat)⟩

def expansion : CutoverChain roundTripFamily roundTripViews low high := by
  refine CutoverChain.cons (F := roundTripFamily) (views := roundTripViews)
    (g := false) (h := true) (s := low.2) (t := high.2) (finish := high)
    () ?_ ?_ ?_ (CutoverChain.nil (F := roundTripFamily) (views := roundTripViews) high)
  · change false ≠ true
    decide
  · rfl
  · intro _ _ _ _
    rfl

def roundTrip : CutoverChain roundTripFamily roundTripViews high high := by
  refine CutoverChain.cons (F := roundTripFamily) (views := roundTripViews)
    (g := true) (h := false) (s := high.2) (t := low.2) (finish := high)
    () ?_ ?_ ?_ expansion
  · change true ≠ false
    decide
  · rfl
  · intro _ _ _ _
    rfl

theorem round_trip_trace :
    (roundTripFamily.restrictObserved roundTripViews).concrete.toLTS.FiniteTrace
      [Sum.inr (),Sum.inr ()] :=
  ⟨high,high,⟨rfl,rfl⟩,roundTrip.run⟩

theorem root_continuously_retained :
    roundTrip.combined.vertex.relates
      (roundTripFamily.component true).topology.root
      (roundTripFamily.component true).topology.root :=
  roundTrip.combined.root

def child : (roundTripFamily.component true).topology.graph.Vertex :=
  (RootedStructure.leftChild singletonTopology singletonTopology).vertex singletonTopology.root

theorem child_removed_on_shrink :
    (retainRoot (topology true) (topology false)).vertex.Removed child := by
  rintro ⟨v,hv⟩
  have bad : child = (topology true).root := hv.1
  change some (Sum.inl singletonTopology.root) = none at bad
  cases bad

-- The endpoint configuration and even the endpoint state are equal.
-- Nevertheless, the child has no continuous identity witness.
theorem no_retention_after_readdition :
    ¬ roundTrip.combined.vertex.relates child child := by
  intro h
  have h' : ((retainRoot (topology true) (topology false)).vertex.compose
      expansion.combined.vertex).relates child child := h
  exact ((retainRoot (topology true) (topology false)).vertex.removed_comp
    expansion.combined.vertex child_removed_on_shrink) ⟨child,h'⟩

theorem concrete_root_observation :
    (roundTripViews true).inner (roundTripFamily.component true).topology.root high.2 = 5 :=
  rfl

theorem round_trip_observation (v w : (roundTripFamily.component true).topology.graph.Vertex)
    (h : roundTrip.combined.vertex.relates v w) :
    (roundTripViews true).inner v high.2 = (roundTripViews true).inner w high.2 :=
  roundTrip.agreement v w h

end DynamicCertifiedExamples
end Holarchy

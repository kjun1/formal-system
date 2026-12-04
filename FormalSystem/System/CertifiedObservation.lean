import FormalSystem.System.Certified
import FormalSystem.System.Observed

set_option warningAsError true

namespace Holarchy

open CategoryTheory

namespace CertifiedSystem
namespace VertexView

variable {A V : Type} {s : CertifiedSystem A}

def concreteObserved (view : VertexView s V) : ObservedSystem A V :=
  ⟨s.topology.graph,⟨s.InnerState,s.inner⟩,view.inner⟩

def publicObserved (view : VertexView s V) : ObservedSystem A V :=
  ⟨s.topology.graph,⟨s.OuterState,s.outer⟩,view.outer⟩

/-- A certified projection is the behavioral restriction of an observed
    morphism precisely with the supplied observation-preservation witness. -/
def abstraction (view : VertexView s V) :
    view.publicObserved ⟶ view.concreteObserved where
  structureMap := 𝟙 s.topology.graph
  restriction := TransitionObject.Hom.ofSimulation
    (X := view.concreteObserved.behavior) (Y := view.publicObserved.behavior)
    s.project s.sound
  preserves v x := (view.preserves v x).symm

end VertexView
end CertifiedSystem

end Holarchy

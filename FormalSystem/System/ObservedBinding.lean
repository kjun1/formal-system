import FormalSystem.System.Observed
import FormalSystem.Core.PartGraph

set_option warningAsError true

namespace Holarchy

namespace ObservedSystem

variable {A V : Type}

-- This constructor binds only the Part-of slice of a Core model.
-- Its vertex carrier is the registry, not a claim of universal activity.
def fromCorePartSlice (m : Model) (t : m.Time) (b : TransitionObject A)
    (observe : m.Individual → b.carrier → V) : ObservedSystem A V :=
  ⟨IdentifiedGraph.partSlice m t,b,observe⟩

theorem core_slice_acyclic (m : Model) (t : m.Time) (b : TransitionObject A)
    (observe : m.Individual → b.carrier → V) (valid : m.HolarchyValid) :
    (fromCorePartSlice m t b observe).graph.Acyclic :=
  IdentifiedGraph.partSlice_acyclic m valid t

end ObservedSystem

end Holarchy

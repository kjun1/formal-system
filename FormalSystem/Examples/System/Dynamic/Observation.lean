import FormalSystem.System.Dynamic.Observation
import FormalSystem.Examples.System.Dynamic.Certified

set_option warningAsError true

namespace Holarchy
namespace DynamicCertifiedExamples

open CertifiedFamily

-- Expose the stored value at each vertex; the retained root is the
-- selected common individual. New children do not need prior values.
def valueViews (reset : Bool) : (family reset).ViewFamily Nat :=
  fun g =>
    { inner := fun _ s => value g s
      outer := fun _ s => value g s
      preserves := fun _ _ => rfl }

def protectedFamily (reset : Bool) : CertifiedFamily Bool Bool Unit :=
  (family reset).restrictObserved (valueViews reset)

theorem safe_preserves :
    (family false).PreservesInner (valueViews false) false true () start.2 extended.2 := by
  intro _ _ _ _
  rfl

theorem safe_restrictions_agree :
    (family false).PreservesOuter (valueViews false) false true ()
      ((family false).component false |>.project start.2)
      ((family false).component true |>.project extended.2) :=
  ((family false).preservation_iff (valueViews false) false true () start.2 extended.2).mp
    safe_preserves

theorem protected_change :
    (protectedFamily false).concrete.toLTS.step start (.inr ()) extended :=
  ⟨safe_change.1,safe_change.2,safe_preserves⟩

theorem protected_reachable :
    (protectedFamily false).concrete.toLTS.Reachable extended :=
  LTS.reachable_step (LTS.reachable_initial ⟨rfl,rfl⟩) protected_change

theorem reset_not_preserved :
    ¬ (family true).PreservesInner (valueViews true) false true () resetStart.2 resetEnd.2 := by
  intro hp
  have allowed : (family true).allowed false () true := ⟨rfl,rfl⟩
  let k := (family true).retention false true () allowed
  have bad := hp allowed _ _ k.root
  change (5 : Nat) = 0 at bad
  omega

-- Both the unchecked reset and its structural edit are possible in the
-- original model. The preservation policy rejects that actual transfer.
theorem reset_rejected :
    (family true).concrete.toLTS.Reachable resetEnd ∧
      ¬ (protectedFamily true).concrete.toLTS.step resetStart (.inr ()) resetEnd := by
  refine ⟨reset_reachable,?_⟩
  intro hs
  exact reset_not_preserved hs.2.2

theorem protected_refines_original (reset : Bool) :
    (protectedFamily reset).concrete.toLTS.TraceRefines (family reset).concrete.toLTS :=
  ((family reset).restricted_trace_refines (valueViews reset)).1

end DynamicCertifiedExamples
end Holarchy

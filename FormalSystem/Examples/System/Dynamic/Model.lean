import FormalSystem.System.Dynamic.Model
import FormalSystem.StructuralEdits

set_option warningAsError true

namespace Holarchy
namespace StorageExample

inductive Mode where
  | old | fresh

-- Deliberately different local state types.
def Local : Mode → Type
  | .old => Nat
  | .fresh => Nat × Unit

def logical : (g : Mode) → Local g → Nat
  | .old, s => s
  | .fresh, s => s.1

def localLTS (g : Mode) : LTS (Local g) Nat where
  initial := fun s => logical g s = 0
  step := fun s a t => a = logical g s ∧ t = s

-- Both local implementations provide the same read behavior from
-- corresponding states, including their ordinary initialization at zero.
theorem static_equiv : (localLTS .old).Bisimilar (localLTS .fresh) := by
  refine ⟨fun s t => logical .old s = logical .fresh t, ?_⟩
  constructor
  · constructor
    · intro s hs
      exact ⟨(s,()), hs, rfl⟩
    · intro s t a s' hr hs
      obtain ⟨ha, he⟩ := hs
      subst s'
      exact ⟨t, ⟨ha.trans hr, rfl⟩, hr⟩
  · constructor
    · intro t ht
      exact ⟨logical .fresh t, ht, rfl⟩
    · intro t s a t' hr ht
      obtain ⟨ha, he⟩ := ht
      subst t'
      exact ⟨s, ⟨ha.trans hr.symm, rfl⟩, hr⟩

def storage (reset : Bool) : DynamicSystem Mode Local Nat Unit where
  initial := fun g s => g = .old ∧ logical g s = 5
  normal := fun g s a t => a = logical g s ∧ t = s
  structural := fun g _ h => g = .old ∧ h = .fresh
  transfer := fun g h _ s t =>
    logical h t = if reset then 0 else logical g s

def oldFive : DynamicState Mode Local := ⟨.old, (5 : Nat)⟩
def freshFive : DynamicState Mode Local := ⟨.fresh, (5,())⟩
def freshZero : DynamicState Mode Local := ⟨.fresh, (0,())⟩

def DataInvariant (z : DynamicState Mode Local) : Prop :=
  logical z.1 z.2 = 5

theorem safe_invariant : (storage false).toLTS.Invariant DataInvariant := by
  apply DynamicSystem.invariant_induction (storage false)
    (fun g s => logical g s = 5)
  · intro g s h
    exact h.2
  · intro g s a t hp hs
    have he : t = s := hs.2
    subst t
    exact hp
  · intro g h r s t hp _ ht
    change logical h t = logical g s at ht
    exact ht.trans hp

-- The safe migration is actually enabled at the nonzero cutover state.
theorem safe_migration_reachable : (storage false).toLTS.Reachable freshFive := by
  have hi : (storage false).toLTS.initial oldFive := ⟨rfl,rfl⟩
  have hs : (storage false).toLTS.step oldFive (.inr ()) freshFive :=
    ⟨⟨rfl,rfl⟩,rfl⟩
  exact LTS.reachable_step (LTS.reachable_initial hi) hs

theorem reset_migration_reachable : (storage true).toLTS.Reachable freshZero := by
  have hi : (storage true).toLTS.initial oldFive := ⟨rfl,rfl⟩
  have hs : (storage true).toLTS.step oldFive (.inr ()) freshZero :=
    ⟨⟨rfl,rfl⟩,rfl⟩
  exact LTS.reachable_step (LTS.reachable_initial hi) hs

-- CE-08: model equivalence alone does not establish runtime transfer safety.
theorem reset_violates_invariant : ¬ (storage true).toLTS.Invariant DataInvariant := by
  intro h
  have bad := h freshZero reset_migration_reachable
  change (0 : Nat) = 5 at bad
  omega

theorem cutover_not_equiv :
    ¬ ((localLTS .old).atState (5 : Nat)).Bisimilar ((localLTS .fresh).atState (0,())) := by
  intro h
  have oldTrace : ((localLTS .old).atState (5 : Nat)).FiniteTrace [5] :=
    ⟨(5 : Nat), (5 : Nat), rfl, LTS.Runs.cons ⟨rfl,rfl⟩ (LTS.Runs.nil _)⟩
  obtain ⟨i, t, hi, run⟩ := (h.trace_iff [5]).mp oldTrace
  change i = (0,()) at hi
  subst i
  cases run with
  | cons hs _ =>
    have bad : (5 : Nat) = 0 := hs.1
    omega

end StorageExample
end Holarchy

import FormalSystem.Representation.Replay

set_option warningAsError true

namespace Holarchy
namespace RepresentationExamples

-- A partial decoder that keeps a Boolean observation but loses hidden state.
def observedCodec : Codec (Bool × Bool) Bool where
  encode := Prod.fst
  decode := fun b => some (b,false)

theorem observed_preserves : observedCodec.Preserves Prod.fst :=
  fun m => ⟨(m.1,false),rfl,rfl⟩

-- Observation-preserving reconstruction does not imply exact reconstruction.
theorem observed_not_lossless : ¬ observedCodec.Lossless := by
  intro h
  have eq : (false,false) = (false,true) :=
    observedCodec.lossless_injective h rfl
  have bad := congrArg Prod.snd eq
  cases bad

-- Store expected prior value and replacement. Mismatched base is rejected.
def guardedDelta : DeltaCodec Nat (Nat × Nat) where
  diff := fun s t => (s,t)
  applyDelta := fun s d => if s = d.1 then some d.2 else none

theorem guarded_correct : guardedDelta.Correct := by
  intro s t
  simp [guardedDelta]

theorem guarded_history_lossless : guardedDelta.historyCodec.Lossless :=
  guardedDelta.history_lossless guarded_correct

theorem wrong_base_rejected :
    guardedDelta.applyDelta 3 (guardedDelta.diff 2 7) = none := by
  decide

theorem ordered_deltas_reconstruct :
    Replay.states guardedDelta.applyDelta 2 [(2,7),(7,9)] =
      some [2,7,9] := by
  decide

theorem reordered_deltas_rejected :
    Replay.states guardedDelta.applyDelta 2 [(7,9),(2,7)] = none := by
  decide

-- The same event labels can have different interpretations.
def addEvent (s e : Nat) : Option Nat := some (s+e)
def setEvent (_ : Nat) (e : Nat) : Option Nat := some e

theorem event_interpretation_matters :
    Replay.final addEvent 0 [2,3] = some 5 ∧
    Replay.final setEvent 0 [2,3] = some 3 := by
  exact ⟨rfl,rfl⟩

-- Equal initial and final states do not determine the intermediate history.
theorem endpoints_do_not_determine_history :
    Replay.final setEvent 0 [1,0] = Replay.final setEvent 0 [2,0] ∧
    Replay.states setEvent 0 [1,0] ≠ Replay.states setEvent 0 [2,0] := by
  constructor
  · rfl
  · decide

end RepresentationExamples
end Holarchy

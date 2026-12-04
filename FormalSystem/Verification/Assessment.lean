import FormalSystem.Behavior.Observation

set_option warningAsError true

namespace Holarchy

inductive Verdict where
  | passed | failed | unknown
  deriving DecidableEq, Repr

/-- Observation, partial measurement and judgment have distinct roles.
    The criterion is supplied, not derived from the measurement. -/
structure Assessment (S O V : Type) where
  observation : ObservationModel S O
  measure : O → Option V
  accepts : V → Bool

namespace Assessment

variable {S O V : Type}

def evaluate (a : Assessment S O V) (o : O) : Verdict :=
  match a.measure o with
  | none => .unknown
  | some v => if a.accepts v then .passed else .failed

theorem unknown_iff (a : Assessment S O V) (o : O) :
    a.evaluate o = .unknown ↔ a.measure o = none := by
  cases hm : a.measure o with
  | none => simp [evaluate,hm]
  | some v => cases hj : a.accepts v <;> simp [evaluate,hm,hj]

theorem pass_iff (a : Assessment S O V) (o : O) :
    a.evaluate o = .passed ↔ ∃ v, a.measure o = some v ∧ a.accepts v = true := by
  cases hm : a.measure o with
  | none => simp [evaluate,hm]
  | some v => cases hj : a.accepts v <;> simp [evaluate,hm,hj]

theorem fail_iff (a : Assessment S O V) (o : O) :
    a.evaluate o = .failed ↔ ∃ v, a.measure o = some v ∧ a.accepts v = false := by
  cases hm : a.measure o with
  | none => simp [evaluate,hm]
  | some v => cases hj : a.accepts v <;> simp [evaluate,hm,hj]

-- A measurement or judgment is not evidence of a property without
-- a sound interpretation of the measurement in the target domain.
def PassSound (a : Assessment S O V) (property : S → Prop) : Prop :=
  ∀ s o v, a.observation.compatible s o → a.measure o = some v →
    a.accepts v = true → property s

def FailSound (a : Assessment S O V) (property : S → Prop) : Prop :=
  ∀ s o v, a.observation.compatible s o → a.measure o = some v →
    a.accepts v = false → ¬ property s

theorem pass_sound (a : Assessment S O V) {property : S → Prop}
    (sound : a.PassSound property) {s : S} {o : O}
    (compatible : a.observation.compatible s o) (passed : a.evaluate o = .passed) :
    property s := by
  obtain ⟨v,hm,hv⟩ := (a.pass_iff o).mp passed
  exact sound s o v compatible hm hv

theorem fail_sound (a : Assessment S O V) {property : S → Prop}
    (sound : a.FailSound property) {s : S} {o : O}
    (compatible : a.observation.compatible s o) (failed : a.evaluate o = .failed) :
    ¬ property s := by
  obtain ⟨v,hm,hv⟩ := (a.fail_iff o).mp failed
  exact sound s o v compatible hm hv

end Assessment
end Holarchy

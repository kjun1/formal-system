import FormalSystem.Representation.Codec
import FormalSystem.Behavior.LTS

set_option warningAsError true

namespace Holarchy

/- A fixed deterministic partial interpretation of stored operations.
    Context, operation versions and external inputs must be included in
    the supplied event/state types if required for reproducibility. -/
namespace Replay

variable {S E : Type}

def final (applyEvent : S → E → Option S) (s : S) : List E → Option S
  | [] => some s
  | e :: es => (applyEvent s e).bind (fun t => final applyEvent t es)

-- Reconstruct every visited state, including the starting state.
def states (applyEvent : S → E → Option S) (s : S) : List E → Option (List S)
  | [] => some [s]
  | e :: es =>
    (applyEvent s e).bind (fun t =>
      (states applyEvent t es).map (fun tail => s :: tail))

theorem final_append (applyEvent : S → E → Option S)
    (xs ys : List E) (s : S) :
    final applyEvent s (xs ++ ys) =
      (final applyEvent s xs).bind (fun t => final applyEvent t ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons e es ih =>
    cases he : applyEvent s e with
    | none => simp [final, he]
    | some t => simpa [final, he] using ih t

theorem states_length (applyEvent : S → E → Option S)
    (events : List E) (s : S) {hist : List S}
    (h : states applyEvent s events = some hist) :
    hist.length = events.length + 1 := by
  induction events generalizing s hist with
  | nil =>
    change some [s] = some hist at h
    have eq := Option.some.inj h
    subst hist
    rfl
  | cons e es ih =>
    cases he : applyEvent s e with
    | none => simp [states, he] at h
    | some t =>
      cases hr : states applyEvent t es with
      | none => simp [states, he, hr] at h
      | some tail =>
        have eq : s :: tail = hist := by
          simpa [states, he, hr] using h
        subst hist
        simp only [List.length_cons]
        rw [ih t hr]

/-- Relate a stored operation to a model-level transition independently
    of the concrete representation. -/
theorem final_run {A : Type} (b : LTS S A)
    (applyEvent : S → E → Option S) (label : E → A)
    (sound : ∀ s e t, applyEvent s e = some t → b.step s (label e) t)
    (events : List E) {s t : S} (h : final applyEvent s events = some t) :
    b.Runs s (events.map label) t := by
  induction events generalizing s with
  | nil =>
    change some s = some t at h
    have eq := Option.some.inj h
    subst t
    exact LTS.Runs.nil s
  | cons e es ih =>
    cases he : applyEvent s e with
    | none => simp [final, he] at h
    | some u =>
      have hr : final applyEvent u es = some t := by
        simpa [final, he] using h
      exact LTS.Runs.cons (sound s e u he) (ih hr)

end Replay

structure DeltaCodec (S D : Type) where
  diff : S → S → D
  applyDelta : S → D → Option S

namespace DeltaCodec

variable {S D : Type}

def Correct (c : DeltaCodec S D) : Prop :=
  ∀ s t, c.applyDelta s (c.diff s t) = some t

-- Encode differences between consecutive states, not differences from
-- the original baseline for every element.
def deltas (c : DeltaCodec S D) (s : S) : List S → List D
  | [] => []
  | t :: ts => c.diff s t :: deltas c t ts

theorem replay_reconstructs (c : DeltaCodec S D) (ok : c.Correct)
    (s : S) (tail : List S) :
    Replay.states c.applyDelta s (c.deltas s tail) = some (s :: tail) := by
  induction tail generalizing s with
  | nil => rfl
  | cons t ts ih =>
    simp [deltas, Replay.states, ok s t, ih t]

-- A nonempty finite history encoded by a baseline plus its ordered deltas.
def historyCodec (c : DeltaCodec S D) : Codec (S × List S) (S × List D) where
  encode := fun h => (h.1, c.deltas h.1 h.2)
  decode := fun d =>
    (Replay.states c.applyDelta d.1 d.2).map (fun hs => (d.1, hs.tail))

theorem history_lossless (c : DeltaCodec S D) (ok : c.Correct) :
    c.historyCodec.Lossless := by
  intro h
  cases h with
  | mk s tail =>
    change (Replay.states c.applyDelta s (c.deltas s tail)).map
      (fun hs => (s, hs.tail)) = some (s, tail)
    rw [c.replay_reconstructs ok s tail]
    rfl

end DeltaCodec
end Holarchy

import FormalSystem.History.Versioning
import FormalSystem.Representation.Replay
import FormalSystem.Behavior.LTS

set_option warningAsError true

namespace Holarchy

namespace Replay

variable {S E : Type}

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

namespace VersionCatalog

variable {V I K C T : Type}

-- This codec reconstructs the selected contents, not IDs or parent links.
theorem selected_history_roundtrip (cat : VersionCatalog V I K C T)
    {D : Type} (codec : DeltaCodec C D) (correct : codec.Correct)
    (v : V) (vs : List V) :
    codec.historyCodec.decode (codec.historyCodec.encode (cat.selectedHistory v vs)) =
      some (cat.selectedHistory v vs) :=
  codec.history_lossless correct (cat.selectedHistory v vs)

end VersionCatalog
end Holarchy

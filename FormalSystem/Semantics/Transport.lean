import FormalSystem.Semantics.Specification
import FormalSystem.Representation.Codec
import FormalSystem.System.Management

set_option warningAsError true

namespace Holarchy

namespace Codec

variable {M D : Type}

-- A lossless representation preserves every sentence of a supplied semantics.
theorem satisfaction_preserved (c : Codec M D) (h : c.Lossless)
    {F : Type} (sem : Semantics M F) (m : M) (p : Specification F) :
    (∃ m', c.decode (c.encode m) = some m' ∧ sem.Satisfies m' p) ↔
      sem.Satisfies m p := by
  constructor
  · intro hr
    obtain ⟨m', hm', hp⟩ := hr
    rw [h m] at hm'
    have eq := Option.some.inj hm'
    subst m'
    exact hp
  · intro hp
    exact ⟨m,h m,hp⟩

end Codec

namespace Migration

variable {S T : Type}

-- A migration compatible with the model reduct transports satisfaction.
theorem translated_satisfaction (m : Migration S T) {F J : Type}
    {src : Semantics S F} {dst : Semantics T J}
    (tr : SemanticTranslation src dst)
    (pres : ∀ s t, m.relates s t → tr.reduct t = s)
    {s : S} {t : T} (hr : m.relates s t) (p : Specification F) :
    dst.Satisfies t (tr.translateSpec p) ↔ src.Satisfies s p := by
  rw [tr.satisfaction_iff t p, pres s t hr]

end Migration
end Holarchy

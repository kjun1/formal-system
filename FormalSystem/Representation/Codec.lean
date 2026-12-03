import FormalSystem.Semantics.Specification

set_option warningAsError true

namespace Holarchy

/-- Representation is distinct from the represented model.
    A decoder may reject data outside its domain. -/
structure Codec (M D : Type) where
  encode : M → D
  decode : D → Option M

namespace Codec

variable {M D E V : Type}

def Lossless (c : Codec M D) : Prop :=
  ∀ m, c.decode (c.encode m) = some m

def Valid (c : Codec M D) (d : D) : Prop :=
  ∃ m, c.decode d = some m

def Preserves (c : Codec M D) (observe : M → V) : Prop :=
  ∀ m, ∃ m', c.decode (c.encode m) = some m' ∧ observe m' = observe m

-- T5: exact reconstruction implies injectivity of the encoding.
theorem lossless_injective (c : Codec M D) (h : c.Lossless)
    {x y : M} (eq : c.encode x = c.encode y) : x = y := by
  have hd := congrArg c.decode eq
  rw [h x, h y] at hd
  exact Option.some.inj hd

theorem lossless_preserves (c : Codec M D) (h : c.Lossless)
    (observe : M → V) : c.Preserves observe :=
  fun m => ⟨m, h m, rfl⟩

-- Colliding encodings are permissible only when all required observations agree.
theorem collision_preserves_observation (c : Codec M D)
    {observe : M → V} (h : c.Preserves observe)
    {x y : M} (eq : c.encode x = c.encode y) : observe x = observe y := by
  obtain ⟨x', hx, ox⟩ := h x
  obtain ⟨y', hy, oy⟩ := h y
  rw [eq, hy] at hx
  have he := Option.some.inj hx
  subst x'
  exact ox.symm.trans oy

def identity (M : Type) : Codec M M where
  encode := fun m => m
  decode := some

theorem identity_lossless (M : Type) : (identity M).Lossless :=
  fun _ => rfl

def compose (c : Codec M D) (d : Codec D E) : Codec M E where
  encode := fun m => d.encode (c.encode m)
  decode := fun e => (d.decode e).bind c.decode

theorem compose_lossless (c : Codec M D) (d : Codec D E)
    (hc : c.Lossless) (hd : d.Lossless) : (c.compose d).Lossless := by
  intro m
  change (d.decode (d.encode (c.encode m))).bind c.decode = some m
  rw [hd]
  exact hc m

/-- Convert an existing representation through its decoded model.
    Invalid source data has no conversion result. -/
def transcode (c : Codec M D) (d : Codec M E) (x : D) : Option E :=
  (c.decode x).map d.encode

theorem transcode_encoded (c : Codec M D) (d : Codec M E)
    (hc : c.Lossless) (m : M) :
    c.transcode d (c.encode m) = some (d.encode m) := by
  change (c.decode (c.encode m)).map d.encode = _
  rw [hc]
  rfl

theorem transcode_preserves_model (c : Codec M D) (d : Codec M E)
    (hd : d.Lossless) {x : D} {m : M}
    (hx : c.decode x = some m) :
    (c.transcode d x).bind d.decode = some m := by
  change ((c.decode x).map d.encode).bind d.decode = _
  rw [hx]
  exact hd m

def canonicalize (c : Codec M D) (d : D) : Option D :=
  (c.decode d).map c.encode

theorem canonicalize_idempotent (c : Codec M D) (h : c.Lossless)
    (d : D) :
    (c.canonicalize d).bind c.canonicalize = c.canonicalize d := by
  cases he : c.decode d with
  | none => simp [canonicalize, he]
  | some m => simp [canonicalize, he, h m]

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
end Holarchy

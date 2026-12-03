import FormalSystem.Foundation.Relations
import FormalSystem.Representation.Replay

set_option warningAsError true

namespace Holarchy

-- A catalog describes versions of managed individuals, not their physical
-- representations. Its carrier V is a set of managed versions; IDs are metadata.
structure VersionCatalog (V I K C T : Type) where
  identifier : V → K
  owner : V → I
  content : V → C
  validTime : V → T
  recordedTime : V → T
  parent : V → V → Prop

namespace VersionCatalog

variable {V I K C T : Type}

def WellFormed (cat : VersionCatalog V I K C T) : Prop :=
  (∀ v w, cat.identifier v = cat.identifier w → v = w) ∧
  (∀ v w, cat.parent v w → cat.owner v = cat.owner w)

def LineageValid (cat : VersionCatalog V I K C T) : Prop :=
  ∀ v, ¬ Path cat.parent v v

def SameContent (cat : VersionCatalog V I K C T) (v w : V) : Prop :=
  cat.content v = cat.content w

theorem same_content_refl (cat : VersionCatalog V I K C T) (v : V) :
    cat.SameContent v v := rfl

theorem same_content_symm (cat : VersionCatalog V I K C T) {v w : V}
    (h : cat.SameContent v w) : cat.SameContent w v := h.symm

theorem same_content_trans (cat : VersionCatalog V I K C T) {v w x : V}
    (h : cat.SameContent v w) (k : cat.SameContent w x) :
    cat.SameContent v x := h.trans k

theorem identifier_content (cat : VersionCatalog V I K C T)
    (wf : cat.WellFormed) {v w : V}
    (h : cat.identifier v = cat.identifier w) : cat.SameContent v w :=
  congrArg cat.content (wf.1 v w h)

theorem lineage_preserves_owner (cat : VersionCatalog V I K C T)
    (wf : cat.WellFormed) {v w : V} (h : Path cat.parent v w) :
    cat.owner v = cat.owner w := by
  induction h with
  | edge h => exact wf.2 _ _ h
  | join _ _ ih1 ih2 => exact ih1.trans ih2

theorem ancestor_asymmetric (cat : VersionCatalog V I K C T)
    (valid : cat.LineageValid) {v w : V} (h : Path cat.parent v w) :
    ¬ Path cat.parent w v :=
  path_asymmetric valid h

-- The selection of version contents is distinct from version lineage.
-- This codec reconstructs the selected contents, not IDs or parent links.
def selectedHistory (cat : VersionCatalog V I K C T)
    (v : V) (vs : List V) : C × List C :=
  (cat.content v, vs.map cat.content)

theorem selected_history_roundtrip (cat : VersionCatalog V I K C T)
    {D : Type} (codec : DeltaCodec C D) (correct : codec.Correct)
    (v : V) (vs : List V) :
    codec.historyCodec.decode (codec.historyCodec.encode (cat.selectedHistory v vs)) =
      some (cat.selectedHistory v vs) :=
  codec.history_lossless correct (cat.selectedHistory v vs)

end VersionCatalog

-- A rank is an optional sufficient certificate of acyclicity, not calendar time.
theorem path_rank_increases {X : Type} {r : X → X → Prop}
    (rank : X → Nat) (strict : ∀ x y, r x y → rank x < rank y)
    {x y : X} (h : Path r x y) : rank x < rank y := by
  induction h with
  | edge h => exact strict _ _ h
  | join _ _ ih1 ih2 => exact Nat.lt_trans ih1 ih2

theorem ranked_acyclic {X : Type} {r : X → X → Prop}
    (rank : X → Nat) (strict : ∀ x y, r x y → rank x < rank y) :
    ∀ x, ¬ Path r x x := by
  intro x h
  exact (Nat.lt_irrefl (rank x)) (path_rank_increases rank strict h)

namespace VersionCatalog

variable {V I K C T : Type}

theorem ranked_lineage (cat : VersionCatalog V I K C T)
    (rank : V → Nat)
    (strict : ∀ v w, cat.parent v w → rank v < rank w) :
    cat.LineageValid :=
  ranked_acyclic rank strict

end VersionCatalog

-- Events are indexed by E independently of V. A revision can produce no version,
-- or record an unchanged content; it is not identified with its output.
structure RevisionLog (E V I C : Type) where
  target : E → I
  before : E → C
  after : E → C
  input : E → V → Prop
  produced : E → V → Prop

namespace RevisionLog

variable {E V I C K T : Type}

def Compatible (log : RevisionLog E V I C) (cat : VersionCatalog V I K C T) : Prop :=
  (∀ e v, log.input e v →
    cat.owner v = log.target e ∧ cat.content v = log.before e) ∧
  (∀ e v, log.produced e v →
    cat.owner v = log.target e ∧ cat.content v = log.after e)

def RecordedLineage (log : RevisionLog E V I C)
    (cat : VersionCatalog V I K C T) : Prop :=
  ∀ e v w, log.input e v → log.produced e w → cat.parent v w

theorem recorded_revision_matches (log : RevisionLog E V I C)
    (cat : VersionCatalog V I K C T) (ok : log.Compatible cat)
    {e : E} {v w : V} (hi : log.input e v) (ho : log.produced e w) :
    cat.owner v = cat.owner w ∧
      cat.content v = log.before e ∧ cat.content w = log.after e := by
  have hv := ok.1 e v hi
  have hw := ok.2 e w ho
  exact ⟨hv.1.trans hw.1.symm,hv.2,hw.2⟩

theorem recorded_revision_has_lineage (log : RevisionLog E V I C)
    (cat : VersionCatalog V I K C T) (recorded : log.RecordedLineage cat)
    (valid : cat.LineageValid) {e : E} {v w : V}
    (hi : log.input e v) (ho : log.produced e w) :
    Path cat.parent v w ∧ v ≠ w := by
  have p := Path.edge (recorded e v w hi ho)
  refine ⟨p,?_⟩
  intro eq
  subst w
  exact valid v p

end RevisionLog

-- Derivation requires more than participating in the same event.
-- Direction: source -> result, so ancestry uses the existing positive closure.
structure Provenance (E V : Type) where
  used : E → V → Prop
  generated : E → V → Prop
  contributes : E → V → V → Prop

namespace Provenance

variable {E V : Type}

def direct (p : Provenance E V) (source result : V) : Prop :=
  ∃ e, p.used e source ∧ p.generated e result ∧ p.contributes e source result

def ancestor (p : Provenance E V) (source result : V) : Prop :=
  Path p.direct source result

theorem ancestor_trans (p : Provenance E V) {a b c : V}
    (h : p.ancestor a b) (k : p.ancestor b c) : p.ancestor a c :=
  Path.join h k

theorem ranked_derivation (p : Provenance E V) (rank : V → Nat)
    (strict : ∀ e a b, p.used e a → p.generated e b →
      p.contributes e a b → rank a < rank b) :
    ∀ v, ¬ p.ancestor v v := by
  apply ranked_acyclic rank
  intro a b h
  obtain ⟨e,hu,hg,hc⟩ := h
  exact strict e a b hu hg hc

end Provenance
end Holarchy

import FormalSystem.History.Versioning
import FormalSystem.System.Dynamic.Model
import Mathlib.Logic.Relation

set_option warningAsError true

namespace Holarchy

-- Configuration is a selected aspect of the state, not the entire state.
structure ConfigurationView (S C : Type) where
  project : S → C
  allowed : C → Prop

namespace ConfigurationView

variable {S C A : Type}

def Valid (cfg : ConfigurationView S C) (s : S) : Prop :=
  cfg.allowed (cfg.project s)

def Changed (cfg : ConfigurationView S C) (s t : S) : Prop :=
  cfg.project s ≠ cfg.project t

theorem changed_implies_state_change (cfg : ConfigurationView S C)
    {s t : S} (h : cfg.Changed s t) : s ≠ t := by
  intro eq
  subst t
  exact h rfl

theorem invariant_of_steps (cfg : ConfigurationView S C) (b : LTS S A)
    (base : ∀ s, b.initial s → cfg.Valid s)
    (closed : ∀ s a t, cfg.Valid s → b.step s a t → cfg.Valid t) :
    b.Invariant cfg.Valid :=
  LTS.invariant_induction base closed

end ConfigurationView

-- Partial and nondeterministic migration is a relation. The choice of
-- observation determines what semantics the migration must preserve.
structure Migration (S T : Type) where
  relates : S → T → Prop

namespace Migration

variable {S T U V : Type}

def Enabled (m : Migration S T) (s : S) : Prop :=
  ∃ t, m.relates s t

def TotalOn (m : Migration S T) (domain : S → Prop) : Prop :=
  ∀ s, domain s → m.Enabled s

def Preserves (m : Migration S T) (source : S → V) (target : T → V) : Prop :=
  ∀ s t, m.relates s t → source s = target t

def identity (S : Type) : Migration S S where
  relates := Eq

def compose (m : Migration S T) (n : Migration T U) : Migration S U where
  relates := fun s u => ∃ t, m.relates s t ∧ n.relates t u

theorem identity_preserves (observe : S → V) :
    (identity S).Preserves observe observe :=
  fun _ _ h => congrArg observe h

theorem identity_total (domain : S → Prop) :
    (identity S).TotalOn domain :=
  fun s _ => ⟨s,rfl⟩

-- T6 for relational, possibly nondeterministic migrations.
theorem compose_preserves (m : Migration S T) (n : Migration T U)
    {f : S → V} {g : T → V} {h : U → V}
    (hm : m.Preserves f g) (hn : n.Preserves g h) :
    (m.compose n).Preserves f h := by
  intro s u hrel
  obtain ⟨t,ht,hu⟩ := hrel
  exact (hm s t ht).trans (hn t u hu)

-- A preserving relation can be empty; totality requires separate witnesses.
theorem compose_total_on (m : Migration S T) (n : Migration T U)
    {p : S → Prop} {q : T → Prop}
    (hm : m.TotalOn p) (hn : n.TotalOn q)
    (image : ∀ s t, p s → m.relates s t → q t) :
    (m.compose n).TotalOn p := by
  intro s hs
  obtain ⟨t,ht⟩ := hm s hs
  obtain ⟨u,hu⟩ := hn t (image s t hs ht)
  exact ⟨u,t,ht,hu⟩

theorem preserves_predicate (m : Migration S T)
    {f : S → V} {g : T → V} (pres : m.Preserves f g)
    (p : V → Prop) {s : S} {t : T} (hr : m.relates s t)
    (hp : p (f s)) : p (g t) := by
  rw [← pres s t hr]
  exact hp

-- A migration compatible with the model reduct transports satisfaction.
theorem translated_satisfaction (m : Migration S T) {F J : Type}
    {src : Semantics S F} {dst : Semantics T J}
    (tr : SemanticTranslation src dst)
    (pres : ∀ s t, m.relates s t → tr.reduct t = s)
    {s : S} {t : T} (hr : m.relates s t) (p : Specification F) :
    dst.Satisfies t (tr.translateSpec p) ↔ src.Satisfies s p := by
  rw [tr.satisfaction_iff t p, pres s t hr]

theorem compose_relation (m : Migration S T) (n : Migration T U) :
    (m.compose n).relates = Relation.Comp m.relates n.relates :=
  rfl

theorem compose_assoc_relation (m : Migration S T) (n : Migration T U)
    (p : Migration U V) :
    ((m.compose n).compose p).relates = (m.compose (n.compose p)).relates :=
  Relation.comp_assoc

end Migration

-- State consistency is distinct from action synchronization in an LTS.
-- This policy models a deterministic partial repair of a pair of states.
structure SyncPolicy (X Y : Type) where
  consistent : X × Y → Prop
  repair : X × Y → Option (X × Y)

namespace SyncPolicy

variable {X Y A : Type}

def Sound (p : SyncPolicy X Y) : Prop :=
  ∀ s t, p.repair s = some t → p.consistent t

def Stable (p : SyncPolicy X Y) : Prop :=
  ∀ s, p.consistent s → p.repair s = some s

def TotalOn (p : SyncPolicy X Y) (domain : X × Y → Prop) : Prop :=
  ∀ s, domain s → ∃ t, p.repair s = some t

theorem successful_repair_idempotent (p : SyncPolicy X Y)
    (sound : p.Sound) (stable : p.Stable)
    {s t : X × Y} (h : p.repair s = some t) : p.repair t = some t :=
  stable t (sound s t h)

theorem repair_idempotent (p : SyncPolicy X Y)
    (sound : p.Sound) (stable : p.Stable) (s : X × Y) :
    (p.repair s).bind p.repair = p.repair s := by
  cases hr : p.repair s with
  | none => rfl
  | some t => exact p.successful_repair_idempotent sound stable hr

theorem restore_exists (p : SyncPolicy X Y) (sound : p.Sound)
    {domain : X × Y → Prop} (total : p.TotalOn domain)
    {s : X × Y} (hs : domain s) :
    ∃ t, p.repair s = some t ∧ p.consistent t := by
  obtain ⟨t,ht⟩ := total s hs
  exact ⟨t,ht,sound s t ht⟩

-- If ordinary transitions also preserve consistency, adding a repair
-- action preserves it over all finite reachable states.
def withRepair (p : SyncPolicy X Y) (b : LTS (X × Y) A) :
    LTS (X × Y) (Sum A Unit) where
  initial := b.initial
  step := fun s a t => match a with
    | .inl a => b.step s a t
    | .inr _ => p.repair s = some t

theorem consistency_invariant (p : SyncPolicy X Y) (b : LTS (X × Y) A)
    (sound : p.Sound)
    (base : ∀ s, b.initial s → p.consistent s)
    (closed : ∀ s a t, p.consistent s → b.step s a t → p.consistent t) :
    (p.withRepair b).Invariant p.consistent := by
  apply LTS.invariant_induction
  · exact base
  · intro s a t hs ht
    cases a with
    | inl a => exact closed s a t hs ht
    | inr _ => exact sound s t ht

end SyncPolicy
end Holarchy

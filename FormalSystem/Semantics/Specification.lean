import FormalSystem.Behavior.Simulation

set_option warningAsError true

namespace Holarchy

/-- A fixed model and sentence domain with an explicit satisfaction relation. -/
structure Semantics (M F : Type) where
  holds : M → F → Prop

abbrev Specification (F : Type) := F → Prop

namespace Semantics

variable {M F : Type}

def Satisfies (sem : Semantics M F) (m : M) (spec : Specification F) : Prop :=
  ∀ f, spec f → sem.holds m f

def Satisfiable (sem : Semantics M F) (spec : Specification F) : Prop :=
  ∃ m, sem.Satisfies m spec

/-- Refinement by model inclusion, not a claim of realizability. -/
def Refines (sem : Semantics M F) (detail abstract : Specification F) : Prop :=
  ∀ m, sem.Satisfies m detail → sem.Satisfies m abstract

theorem refines_refl (sem : Semantics M F) (p : Specification F) :
    sem.Refines p p :=
  fun _ h => h

theorem refines_trans (sem : Semantics M F) {p q r : Specification F}
    (h : sem.Refines p q) (k : sem.Refines q r) : sem.Refines p r :=
  fun m hm => k m (h m hm)

theorem sentence_inclusion_refines (sem : Semantics M F)
    {detail abstract : Specification F}
    (h : ∀ f, abstract f → detail f) : sem.Refines detail abstract :=
  fun _ hm f hf => hm f (h f hf)

theorem satisfies_union_iff (sem : Semantics M F) (m : M)
    (p q : Specification F) :
    sem.Satisfies m (fun f => p f ∨ q f) ↔
      sem.Satisfies m p ∧ sem.Satisfies m q := by
  constructor
  · intro h
    exact ⟨fun f hf => h f (Or.inl hf), fun f hf => h f (Or.inr hf)⟩
  · intro h f hf
    cases hf with
    | inl hp => exact h.1 f hp
    | inr hq => exact h.2 f hq

theorem refinement_preserves_satisfiability_upwards (sem : Semantics M F)
    {detail abstract : Specification F}
    (h : sem.Refines detail abstract) (sat : sem.Satisfiable detail) :
    sem.Satisfiable abstract := by
  obtain ⟨m, hm⟩ := sat
  exact ⟨m, h m hm⟩

end Semantics

/-- A satisfaction-preserving translation between two fixed semantic domains.
    The sentence map is covariant; the model reduct is contravariant.
    This is a fragment of institution-style semantics, not a full institution. -/
structure SemanticTranslation {M N F G : Type}
    (src : Semantics M F) (dst : Semantics N G) where
  sentence : F → G
  reduct : N → M
  satisfaction : ∀ m f, dst.holds m (sentence f) ↔ src.holds (reduct m) f

namespace SemanticTranslation

variable {M N O F G J : Type}
variable {src : Semantics M F} {dst : Semantics N G} {fin : Semantics O J}

def translateSpec (t : SemanticTranslation src dst) (p : Specification F) :
    Specification G :=
  fun g => ∃ f, p f ∧ t.sentence f = g

theorem satisfaction_iff (t : SemanticTranslation src dst)
    (m : N) (p : Specification F) :
    dst.Satisfies m (t.translateSpec p) ↔ src.Satisfies (t.reduct m) p := by
  constructor
  · intro h f hf
    exact (t.satisfaction m f).mp (h (t.sentence f) ⟨f,hf,rfl⟩)
  · intro h g hg
    obtain ⟨f, hf, heq⟩ := hg
    subst g
    exact (t.satisfaction m f).mpr (h f hf)

def identity (sem : Semantics M F) : SemanticTranslation sem sem where
  sentence := fun f => f
  reduct := fun m => m
  satisfaction := fun _ _ => Iff.rfl

def compose (t : SemanticTranslation src dst) (u : SemanticTranslation dst fin) :
    SemanticTranslation src fin where
  sentence := fun f => u.sentence (t.sentence f)
  reduct := fun m => t.reduct (u.reduct m)
  satisfaction := fun m f =>
    (u.satisfaction m (t.sentence f)).trans (t.satisfaction (u.reduct m) f)

theorem translate_compose_iff (t : SemanticTranslation src dst)
    (u : SemanticTranslation dst fin) (p : Specification F) (j : J) :
    (t.compose u).translateSpec p j ↔ u.translateSpec (t.translateSpec p) j := by
  constructor
  · intro h
    obtain ⟨f, hf, heq⟩ := h
    exact ⟨t.sentence f, ⟨f,hf,rfl⟩, heq⟩
  · intro h
    obtain ⟨g, ⟨f,hf,heq⟩, hg⟩ := h
    subst g
    exact ⟨f,hf,hg⟩

theorem translate_refinement (t : SemanticTranslation src dst)
    {detail abstract : Specification F} (h : src.Refines detail abstract) :
    dst.Refines (t.translateSpec detail) (t.translateSpec abstract) := by
  intro m hm
  exact (t.satisfaction_iff m abstract).mpr
    (h (t.reduct m) ((t.satisfaction_iff m detail).mp hm))

theorem satisfiable_reduct (t : SemanticTranslation src dst) {p : Specification F}
    (h : dst.Satisfiable (t.translateSpec p)) : src.Satisfiable p := by
  obtain ⟨m, hm⟩ := h
  exact ⟨t.reduct m, (t.satisfaction_iff m p).mp hm⟩

-- The converse needs an expansion witness, not just preservation of truth.
theorem satisfiable_expand (t : SemanticTranslation src dst)
    (expand : ∀ m : M, ∃ n : N, t.reduct n = m)
    {p : Specification F} (h : src.Satisfiable p) :
    dst.Satisfiable (t.translateSpec p) := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨n, hn⟩ := expand m
  apply Exists.intro n
  apply (t.satisfaction_iff n p).mpr
  rw [hn]
  exact hm

end SemanticTranslation

namespace LTS

variable {S T A : Type}

def traceSemantics (S A : Type) : Semantics (LTS S A) (List A → Prop) where
  holds := fun b p => ∀ w, b.FiniteTrace w → p w

def stateSemantics (S A : Type) : Semantics (LTS S A) (S → Prop) where
  holds := fun b p => b.Invariant p

theorem trace_spec_of_refinement {b : LTS S A} {c : LTS T A}
    (h : b.TraceRefines c) {p : Specification (List A → Prop)}
    (hc : (traceSemantics T A).Satisfies c p) :
    (traceSemantics S A).Satisfies b p :=
  fun f hf w hw => hc f hf w (h w hw)

end LTS
end Holarchy

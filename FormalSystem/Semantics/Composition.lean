import FormalSystem.Semantics.Contract

set_option warningAsError true

namespace Holarchy

-- A semantic composition uses one common history with local projections.
-- Abstraction maps may forget information, so witnesses of different
-- projected facts must not be silently identified.
structure CompositionAbstraction (I X Y : Type) (H K : I → Type) where
  project : (i : I) → X → H i
  abstractProject : (i : I) → Y → K i
  abstract : X → Y
  localAbstract : (i : I) → H i → K i
  coupling : X → Prop
  abstractCoupling : Y → Prop

namespace CompositionAbstraction

variable {I X Y : Type} {H K : I → Type}

def image {S T : Type} (f : S → T) (language : S → Prop) : T → Prop :=
  fun t => ∃ s, language s ∧ f s = t

def concrete (a : CompositionAbstraction I X Y H K)
    (language : (i : I) → H i → Prop) : X → Prop :=
  Contract.combinedLanguage a.project language a.coupling

def abstractLocal (a : CompositionAbstraction I X Y H K)
    (language : (i : I) → H i → Prop) : (i : I) → K i → Prop :=
  fun i => image (a.localAbstract i) (language i)

def composedAbstract (a : CompositionAbstraction I X Y H K)
    (language : (i : I) → H i → Prop) : Y → Prop :=
  Contract.combinedLanguage a.abstractProject (a.abstractLocal language) a.abstractCoupling

def Commuting (a : CompositionAbstraction I X Y H K) : Prop :=
  ∀ i x, a.localAbstract i (a.project i x) = a.abstractProject i (a.abstract x)

def CouplingSound (a : CompositionAbstraction I X Y H K) : Prop :=
  ∀ x, a.coupling x → a.abstractCoupling (a.abstract x)

-- T7: abstraction after composition is included in composition after
-- abstraction, provided both local projection and coupling are sound.
theorem sound (a : CompositionAbstraction I X Y H K)
    (language : (i : I) → H i → Prop)
    (commutes : a.Commuting) (couplingSound : a.CouplingSound) :
    ∀ y, image a.abstract (a.concrete language) y → a.composedAbstract language y := by
  intro y hy
  obtain ⟨x,hx,he⟩ := hy
  subst y
  exact ⟨couplingSound x hx.1,
    fun i => ⟨a.project i x,hx.2 i,commutes i x⟩⟩

-- Exactness requires a common concrete witness, not just separate local
-- witnesses or an exact image of the coupling predicate.
def JointLift (a : CompositionAbstraction I X Y H K)
    (language : (i : I) → H i → Prop) : Prop :=
  ∀ y, a.abstractCoupling y →
    (∀ i, ∃ h, language i h ∧ a.localAbstract i h = a.abstractProject i y) →
    ∃ x, a.abstract x = y ∧ a.coupling x ∧ ∀ i, language i (a.project i x)

theorem reverse_iff_jointLift (a : CompositionAbstraction I X Y H K)
    (language : (i : I) → H i → Prop) :
    (∀ y, a.composedAbstract language y → image a.abstract (a.concrete language) y) ↔
      a.JointLift language := by
  constructor
  · intro reverse y hg hl
    obtain ⟨x,hx,he⟩ := reverse y ⟨hg,hl⟩
    exact ⟨x,he,hx.1,hx.2⟩
  · intro lift y hy
    obtain ⟨x,he,hg,hl⟩ := lift y hy.1 hy.2
    exact ⟨x,⟨hg,hl⟩,he⟩

theorem exact_iff_jointLift (a : CompositionAbstraction I X Y H K)
    (language : (i : I) → H i → Prop)
    (commutes : a.Commuting) (couplingSound : a.CouplingSound) :
    (∀ y, image a.abstract (a.concrete language) y ↔ a.composedAbstract language y) ↔
      a.JointLift language := by
  constructor
  · intro eq
    exact (a.reverse_iff_jointLift language).mp (fun y => (eq y).mpr)
  · intro lift y
    exact ⟨a.sound language commutes couplingSound y,
      (a.reverse_iff_jointLift language).mpr lift y⟩

-- Prove a guarantee on the overapproximation and transfer it back.
-- Applicability and progress are not consequences of overapproximation.
theorem contract_transfer (a : CompositionAbstraction I X Y H K)
    (language : (i : I) → H i → Prop)
    (commutes : a.Commuting) (couplingSound : a.CouplingSound)
    (c : Contract Y) (ok : c.Conforms (a.composedAbstract language)) :
    (c.pullback a.abstract).Conforms (a.concrete language) := by
  apply (c.conforms_pullback_iff a.abstract (a.concrete language)).mpr
  exact Contract.conforms_mono (a.sound language commutes couplingSound) ok

end CompositionAbstraction
end Holarchy

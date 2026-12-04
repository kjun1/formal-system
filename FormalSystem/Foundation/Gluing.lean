import Mathlib.Logic.Function.Coequalizer

set_option warningAsError true

namespace Holarchy

namespace CarrierGluing

variable {K L R X : Type}

-- Glue the two summands along the specified common carrier.
-- The standard coequalizer takes the equivalence closure of those identifications.
abbrev Carrier (f : K → L) (g : K → R) :=
  Function.Coequalizer (@Sum.inl L R ∘ f) (@Sum.inr L R ∘ g)

def left (f : K → L) (g : K → R) (l : L) : Carrier f g :=
  Function.Coequalizer.mk (@Sum.inl L R ∘ f) (@Sum.inr L R ∘ g) (.inl l)

def right (f : K → L) (g : K → R) (r : R) : Carrier f g :=
  Function.Coequalizer.mk (@Sum.inl L R ∘ f) (@Sum.inr L R ∘ g) (.inr r)

theorem agree (f : K → L) (g : K → R) (k : K) :
    left f g (f k) = right f g (g k) :=
  Function.Coequalizer.condition (@Sum.inl L R ∘ f) (@Sum.inr L R ∘ g) k

def descend (f : K → L) (g : K → R) (p : L → X) (q : R → X)
    (agreeMaps : ∀ k, p (f k) = q (g k)) : Carrier f g → X :=
  Function.Coequalizer.desc (@Sum.inl L R ∘ f) (@Sum.inr L R ∘ g)
    (Sum.elim p q) (funext agreeMaps)

theorem descend_unique (f : K → L) (g : K → R)
    (p : L → X) (q : R → X) (ag : ∀ k, p (f k) = q (g k))
    (h : Carrier f g → X)
    (hl : ∀ l, h (left f g l) = p l)
    (hr : ∀ r, h (right f g r) = q r) :
    h = descend f g p q ag := by
  funext x
  obtain ⟨y,rfl⟩ :=
    Function.Coequalizer.mk_surjective (@Sum.inl L R ∘ f) (@Sum.inr L R ∘ g) x
  cases y with
  | inl l => exact hl l
  | inr r => exact hr r

end CarrierGluing

end Holarchy

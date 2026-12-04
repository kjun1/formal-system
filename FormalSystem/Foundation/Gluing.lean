import Lean

set_option warningAsError true

namespace Holarchy

namespace CarrierGluing

variable {K L R X : Type}

-- The quotient identifies precisely the pairs specified by the common
-- carrier, modulo the equivalence closure inherent in Quot.
inductive GlueRel (f : K → L) (g : K → R) : Sum L R → Sum L R → Prop where
  | bridge (k : K) : GlueRel f g (.inl (f k)) (.inr (g k))

abbrev Carrier (f : K → L) (g : K → R) := Quot (GlueRel f g)

def left (f : K → L) (g : K → R) (l : L) : Carrier f g :=
  Quot.mk _ (.inl l)

def right (f : K → L) (g : K → R) (r : R) : Carrier f g :=
  Quot.mk _ (.inr r)

theorem agree (f : K → L) (g : K → R) (k : K) :
    left f g (f k) = right f g (g k) :=
  Quot.sound (GlueRel.bridge k)

def descend (f : K → L) (g : K → R) (p : L → X) (q : R → X)
    (agreeMaps : ∀ k, p (f k) = q (g k)) : Carrier f g → X :=
  Quot.lift (Sum.elim p q) (by
    intro a b h
    cases h with
    | bridge k => exact agreeMaps k)

theorem descend_unique (f : K → L) (g : K → R)
    (p : L → X) (q : R → X) (ag : ∀ k, p (f k) = q (g k))
    (h : Carrier f g → X)
    (hl : ∀ l, h (left f g l) = p l)
    (hr : ∀ r, h (right f g r) = q r) :
    h = descend f g p q ag := by
  funext x
  refine Quot.inductionOn x ?_
  intro y
  cases y with
  | inl l => exact hl l
  | inr r => exact hr r

end CarrierGluing

end Holarchy

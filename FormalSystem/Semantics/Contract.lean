import FormalSystem.Semantics.Specification

set_option warningAsError true

namespace Holarchy

/-- Assumption and guarantee are predicates on a shared semantic domain. -/
structure Contract (H : Type) where
  premise : H → Prop
  promise : H → Prop

namespace Contract

variable {H : Type}

def Admits (c : Contract H) (h : H) : Prop :=
  c.premise h → c.promise h

def Conforms (c : Contract H) (language : H → Prop) : Prop :=
  ∀ h, language h → c.Admits h

/-- At least one behavior is actually inside the assumption. -/
def Applicable (c : Contract H) (language : H → Prop) : Prop :=
  ∃ h, language h ∧ c.premise h

def Nonvacuous (c : Contract H) (language : H → Prop) : Prop :=
  c.Conforms language ∧ c.Applicable language

/-- Existential feasibility, strictly weaker than a uniform implementable policy. -/
def WitnessRealizable (c : Contract H) (feasible : H → Prop) : Prop :=
  ∃ h, feasible h ∧ c.premise h ∧ c.promise h

theorem nonvacuous_witness {c : Contract H} {language : H → Prop}
    (h : c.Nonvacuous language) : c.WitnessRealizable language := by
  obtain ⟨w, hw, ha⟩ := h.2
  exact ⟨w, hw, ha, h.1 w hw ha⟩

/-- Sufficient refinement rule: weaker premises and stronger promises on
    the abstract premise. It does not imply that any premise is achievable. -/
structure Refines (detail abstract : Contract H) : Prop where
  premiseWeakens : ∀ h, abstract.premise h → detail.premise h
  promiseStrengthens : ∀ h, abstract.premise h → detail.promise h → abstract.promise h

theorem Refines.refl (c : Contract H) : c.Refines c :=
  ⟨fun _ h => h, fun _ _ h => h⟩

theorem Refines.trans {d c b : Contract H} (h : d.Refines c) (k : c.Refines b) :
    d.Refines b := by
  constructor
  · intro x hx
    exact h.premiseWeakens x (k.premiseWeakens x hx)
  · intro x hx hd
    exact k.promiseStrengthens x hx
      (h.promiseStrengthens x (k.premiseWeakens x hx) hd)

theorem Refines.admits {d c : Contract H} (h : d.Refines c)
    {x : H} (hd : d.Admits x) : c.Admits x :=
  fun ha => h.promiseStrengthens x ha (hd (h.premiseWeakens x ha))

theorem Refines.conforms {d c : Contract H} (h : d.Refines c)
    {language : H → Prop} (hd : d.Conforms language) : c.Conforms language :=
  fun x hx => h.admits (hd x hx)

theorem conforms_mono {c : Contract H} {small large : H → Prop}
    (incl : ∀ h, small h → large h) (hc : c.Conforms large) :
    c.Conforms small :=
  fun h hh => hc h (incl h hh)

def pullback {K : Type} (c : Contract H) (f : K → H) : Contract K where
  premise := fun k => c.premise (f k)
  promise := fun k => c.promise (f k)

theorem conforms_pullback_iff {K : Type} (c : Contract H) (f : K → H)
    (language : K → Prop) :
    (c.pullback f).Conforms language ↔
      c.Conforms (fun h => ∃ k, language k ∧ f k = h) := by
  constructor
  · intro hc h hh
    obtain ⟨k, hk, eq⟩ := hh
    subst h
    exact hc k hk
  · intro hc k hk
    exact hc (f k) ⟨k,hk,rfl⟩

/-- Robust policy-level realizability relative to the supplied environment
    and outcome semantics: a nonempty environment domain, one allowed
    policy, nonempty outcomes for each legal environment, and every such
    outcome satisfying both the assumption and guarantee. -/
def UniformRealizable {E P : Type} (c : Contract H)
    (env : E → Prop) (allowed : P → Prop) (exec : P → E → H → Prop) : Prop :=
  (∃ e, env e) ∧
  ∃ p, allowed p ∧ ∀ e, env e →
    (∃ h, exec p e h) ∧
    (∀ h, exec p e h → c.premise h ∧ c.promise h)

theorem uniform_implies_witness {E P : Type} {c : Contract H}
    {env : E → Prop} {allowed : P → Prop} {exec : P → E → H → Prop}
    (h : c.UniformRealizable env allowed exec) :
    c.WitnessRealizable (fun w => ∃ p e, allowed p ∧ env e ∧ exec p e w) := by
  obtain ⟨⟨e, he⟩, p, hp, hr⟩ := h
  obtain ⟨⟨w, hw⟩, all⟩ := hr e he
  exact ⟨w, ⟨p,e,hp,he,hw⟩, all w hw⟩

-- A family of heterogeneous local histories, related to one global history.
def combinedLanguage {I X : Type} {Hist : I → Type}
    (proj : (i : I) → X → Hist i)
    (language : (i : I) → Hist i → Prop)
    (gamma : X → Prop) : X → Prop :=
  fun h => gamma h ∧ ∀ i, language i (proj i h)

/-- T10: the global implication is an explicit proof obligation. -/
theorem compose_sound {I X : Type} {Hist : I → Type}
    (proj : (i : I) → X → Hist i)
    (language : (i : I) → Hist i → Prop)
    (gamma : X → Prop)
    (contracts : (i : I) → Contract (Hist i)) (whole : Contract X)
    (localOK : ∀ i, (contracts i).Conforms (language i))
    (discharge : ∀ h, whole.premise h → gamma h →
      (∀ i, (contracts i).Admits (proj i h)) → whole.promise h) :
    whole.Conforms (combinedLanguage proj language gamma) := by
  intro h hh ha
  apply discharge h ha hh.1
  intro i
  exact localOK i (proj i h) (hh.2 i)

/-- A noncircular two-component discharge rule: the first guarantee
    establishes the second premise under the global premise and coupling. -/
theorem serial_sound {X H1 H2 : Type}
    (proj1 : X → H1) (proj2 : X → H2)
    (l1 : H1 → Prop) (l2 : H2 → Prop) (gamma : X → Prop)
    (c1 : Contract H1) (c2 : Contract H2) (whole : Contract X)
    (ok1 : c1.Conforms l1) (ok2 : c2.Conforms l2)
    (first : ∀ h, whole.premise h → gamma h → c1.premise (proj1 h))
    (second : ∀ h, whole.premise h → gamma h → c1.promise (proj1 h) →
      c2.premise (proj2 h))
    (sufficient : ∀ h, whole.premise h → gamma h → c1.promise (proj1 h) →
      c2.promise (proj2 h) → whole.promise h) :
    whole.Conforms (fun h => gamma h ∧ l1 (proj1 h) ∧ l2 (proj2 h)) := by
  intro h hh ha
  have g1 := ok1 (proj1 h) hh.2.1 (first h ha hh.1)
  have g2 := ok2 (proj2 h) hh.2.2 (second h ha hh.1 g1)
  exact sufficient h ha hh.1 g1 g2

end Contract

namespace LTS

variable {S T A : Type}

theorem trace_contract_of_refinement {b : LTS S A} {c : LTS T A}
    {k : Contract (List A)} (h : b.TraceRefines c)
    (hc : k.Conforms c.FiniteTrace) : k.Conforms b.FiniteTrace :=
  Contract.conforms_mono h hc

theorem trace_contract_of_simulation {b : LTS S A} {c : LTS T A}
    {R : S → T → Prop} {k : Contract (List A)}
    (h : Simulation b c R) (hc : k.Conforms c.FiniteTrace) :
    k.Conforms b.FiniteTrace :=
  trace_contract_of_refinement h.trace_refines hc

end LTS
end Holarchy

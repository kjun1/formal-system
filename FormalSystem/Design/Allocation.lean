import FormalSystem.Design.Intent
import FormalSystem.Foundation.Relations

set_option warningAsError true

namespace Holarchy

/-- Allocation records an association, not evidence of realization.
    R and I are role carriers for the assigned definition and individual. -/
structure Allocation (R I : Type) where
  assigned : R → I → Prop

namespace Allocation

variable {R I : Type}

def Covered (a : Allocation R I) (required : R → Prop) : Prop :=
  ∀ r, required r → ∃ i, a.assigned r i

def Supported (a : Allocation R I) (required : R → Prop)
    (capable : I → R → Prop) : Prop :=
  ∀ r, required r → ∃ i, a.assigned r i ∧ capable i r

theorem supported_covered (a : Allocation R I) {required : R → Prop}
    {capable : I → R → Prop} (h : a.Supported required capable) :
    a.Covered required := by
  intro r hr
  obtain ⟨i,hi,_⟩ := h r hr
  exact ⟨i,hi⟩

-- Coverage plus actual discharge by assigned subjects gives discharged
-- requirements; the mapping from local discharge to a global goal is
-- an independent proof obligation.
theorem covered_discharge (a : Allocation R I) {required : R → Prop}
    {fulfilled : I → R → Prop}
    (coverage : a.Covered required)
    (discharge : ∀ r i, required r → a.assigned r i → fulfilled i r) :
    ∀ r, required r → ∃ i, a.assigned r i ∧ fulfilled i r := by
  intro r hr
  obtain ⟨i,hi⟩ := coverage r hr
  exact ⟨i,hi,discharge r i hr hi⟩

end Allocation

structure Responsibility (I R C : Type) where
  assigned : I → R → C → Prop

def Responsibility.allocationAt {I R C : Type}
    (r : Responsibility I R C) (c : C) : Allocation R I where
  assigned := fun requirement individual => r.assigned individual requirement c

-- Normative authorization and descriptive ability are independent.
structure AuthorityModel (I O C : Type) where
  permitted : I → I → O → C → Prop
  executable : I → I → O → C → Prop

namespace AuthorityModel

variable {I O C P : Type}

def Admissible (m : AuthorityModel I O C)
    (actor target : I) (o : O) (c : C) : Prop :=
  m.permitted actor target o c ∧ m.executable actor target o c

def AuthorizedPolicy (m : AuthorityModel I O C) (actor : I) (c : C)
    (needed : P → I → O → Prop) (p : P) : Prop :=
  ∀ target o, needed p target o → m.permitted actor target o c

def ExecutablePolicy (m : AuthorityModel I O C) (actor : I) (c : C)
    (needed : P → I → O → Prop) (p : P) : Prop :=
  ∀ target o, needed p target o → m.executable actor target o c

def ResponsibilityFeasible (m : AuthorityModel I O C) (actor : I) (c : C)
    (needed : P → I → O → Prop) (sufficient : P → Prop) : Prop :=
  ∃ p, sufficient p ∧ m.AuthorizedPolicy actor c needed p ∧
    m.ExecutablePolicy actor c needed p

theorem feasible_policy_admissible (m : AuthorityModel I O C)
    {actor : I} {c : C} {needed : P → I → O → Prop} {sufficient : P → Prop}
    (h : m.ResponsibilityFeasible actor c needed sufficient) :
    ∃ p, sufficient p ∧ ∀ target o, needed p target o →
      m.Admissible actor target o c := by
  obtain ⟨p,hp,ha,he⟩ := h
  exact ⟨p,hp,fun t o hn => ⟨ha t o hn,he t o hn⟩⟩

end AuthorityModel

-- Typed projection of design links. These tags classify mathematical
-- roles, not additional domain primitives. Every link is a recorded claim.
inductive DesignNode (R F I V : Type) where
  | requirement : R → DesignNode R F I V
  | functionality : F → DesignNode R F I V
  | individual : I → DesignNode R F I V
  | verification : V → DesignNode R F I V

structure DesignTrace (R F I V : Type) where
  refinedBy : R → F → Prop
  allocation : Allocation F I
  checkedBy : R → V → Prop

namespace DesignTrace

variable {R F I V H : Type}

def edge (d : DesignTrace R F I V) :
    DesignNode R F I V → DesignNode R F I V → Prop
  | .requirement r, .functionality f => d.refinedBy r f
  | .functionality f, .individual i => d.allocation.assigned f i
  | .requirement r, .verification v => d.checkedBy r v
  | _, _ => False

def ImplementationPath (d : DesignTrace R F I V) (r : R) (i : I) : Prop :=
  ∃ f, d.refinedBy r f ∧ d.allocation.assigned f i

def Covered (d : DesignTrace R F I V) (selected : R → Prop) : Prop :=
  ∀ r, selected r → (∃ i, d.ImplementationPath r i) ∧ ∃ v, d.checkedBy r v

theorem implementation_trace (d : DesignTrace R F I V)
    {r : R} {i : I} (h : d.ImplementationPath r i) :
    Relation.TransGen d.edge (.requirement r) (.individual i) := by
  obtain ⟨f,hr,ha⟩ := h
  exact Relation.TransGen.trans (Relation.TransGen.single (show d.edge (.requirement r) (.functionality f) from hr))
    (Relation.TransGen.single (show d.edge (.functionality f) (.individual i) from ha))

theorem covered_paths (d : DesignTrace R F I V)
    {selected : R → Prop} (h : d.Covered selected) {r : R} (hr : selected r) :
    (∃ i, Relation.TransGen d.edge (.requirement r) (.individual i)) ∧
      ∃ v, Relation.TransGen d.edge (.requirement r) (.verification v) := by
  obtain ⟨⟨i,hi⟩,v,hv⟩ := h r hr
  exact ⟨⟨i,d.implementation_trace hi⟩,v,Relation.TransGen.single hv⟩

-- Design traces alone do not prove the effect. This sufficient rule
-- requires semantic evidence for every linked function used in a refinement,
-- plus an explicit implication from those effects to the requirement.
theorem requirements_from_functions (d : DesignTrace R F I V)
    (requirements : R → Requirement I H) (selected : R → Prop)
    (effect : F → H → Prop) (realized : I → F → H → Prop)
    {language : H → Prop}
    (allocated : ∀ r f, selected r → d.refinedBy r f →
      ∃ i, d.allocation.assigned f i)
    (implementation : ∀ i f h, language h →
      d.allocation.assigned f i → realized i f h)
    (effectSound : ∀ i f h, realized i f h → effect f h)
    (sufficient : ∀ r h, selected r → (requirements r).condition h →
      (∀ f, d.refinedBy r f → effect f h) → (requirements r).required h) :
    Requirement.ConformsAll requirements selected language := by
  intro h hl r hr hc
  apply sufficient r h hr hc
  intro f hf
  obtain ⟨i,hi⟩ := allocated r f hr hf
  exact effectSound i f h (implementation i f h hl hi)

end DesignTrace
end Holarchy

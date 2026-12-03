import FormalSystem.Behavior.Simulation

set_option warningAsError true

namespace Holarchy

/-- Fixed meta-rules govern a system whose configuration and local state may change.
    Normal steps stay in one fiber; reconfiguration has separate structural
    admissibility and state-transfer relations. -/
structure DynamicSystem (G : Type) (Local : G → Type) (A R : Type) where
  initial : (g : G) → Local g → Prop
  normal : (g : G) → Local g → A → Local g → Prop
  structural : G → R → G → Prop
  transfer : (g h : G) → R → Local g → Local h → Prop

namespace DynamicSystem

variable {G H A R : Type} {Local : G → Type} {Abstract : H → Type}

def NormalStep (d : DynamicSystem G Local A R)
    (x : DynamicState G Local) (a : A) (y : DynamicState G Local) : Prop :=
  ∃ (g : G) (s t : Local g), x = ⟨g,s⟩ ∧ y = ⟨g,t⟩ ∧ d.normal g s a t

def ReconfigStep (d : DynamicSystem G Local A R)
    (x : DynamicState G Local) (r : R) (y : DynamicState G Local) : Prop :=
  d.structural x.1 r y.1 ∧ d.transfer x.1 y.1 r x.2 y.2

def toLTS (d : DynamicSystem G Local A R) :
    LTS (DynamicState G Local) (Sum A R) where
  initial := fun x => d.initial x.1 x.2
  step := fun x a y => match a with
    | .inl a => d.NormalStep x a y
    | .inr r => d.ReconfigStep x r y

theorem normal_preserves_structure (d : DynamicSystem G Local A R)
    {x y : DynamicState G Local} {a : A}
    (h : d.toLTS.step x (.inl a) y) : sameStructure x y := by
  change d.NormalStep x a y at h
  obtain ⟨g, s, t, hx, hy, _⟩ := h
  subst x
  subst y
  rfl

theorem reconfig_iff (d : DynamicSystem G Local A R)
    (x y : DynamicState G Local) (r : R) :
    d.toLTS.step x (.inr r) y ↔
      d.structural x.1 r y.1 ∧ d.transfer x.1 y.1 r x.2 y.2 :=
  Iff.rfl

-- Existence of a result is a separate obligation from preservation.
theorem reconfig_enabled (d : DynamicSystem G Local A R)
    {g h : G} {s : Local g} {r : R}
    (hs : d.structural g r h)
    (total : ∃ t : Local h, d.transfer g h r s t) :
    ∃ y : DynamicState G Local, d.toLTS.step ⟨g,s⟩ (.inr r) y := by
  obtain ⟨t, ht⟩ := total
  exact ⟨⟨h,t⟩, hs, ht⟩

/-- T12: a family of local invariants is preserved by all finite runs,
    provided both normal transitions and allowed transfers preserve it. -/
theorem invariant_induction (d : DynamicSystem G Local A R)
    (p : (g : G) → Local g → Prop)
    (base : ∀ g s, d.initial g s → p g s)
    (normal : ∀ g s a t, p g s → d.normal g s a t → p g t)
    (reconfig : ∀ g h r s t, p g s → d.structural g r h →
      d.transfer g h r s t → p h t) :
    d.toLTS.Invariant (fun x => p x.1 x.2) := by
  apply LTS.invariant_induction
  · intro x hi
    exact base x.1 x.2 hi
  · intro x a y hp hs
    cases a with
    | inl a =>
      change d.NormalStep x a y at hs
      obtain ⟨g, s, t, hx, hy, ht⟩ := hs
      subst x
      subst y
      exact normal g s a t hp ht
    | inr r =>
      change d.ReconfigStep x r y at hs
      exact reconfig x.1 y.1 r x.2 y.2 hp hs.1 hs.2

theorem reconfig_preserves_observation (d : DynamicSystem G Local A R)
    {V : Type} (observe : (g : G) → Local g → V)
    (preserve : ∀ g h r s t, d.structural g r h →
      d.transfer g h r s t → observe g s = observe h t)
    {x y : DynamicState G Local} {r : R}
    (hs : d.toLTS.step x (.inr r) y) :
    observe x.1 x.2 = observe y.1 y.2 :=
  preserve x.1 y.1 r x.2 y.2 hs.1 hs.2

/-- A family of cross-configuration relations gives a relation on the two
    dependent state spaces. -/
def FiberRel (rel : (g : G) → (h : H) → Local g → Abstract h → Prop)
    (x : DynamicState G Local) (y : DynamicState H Abstract) : Prop :=
  rel x.1 y.1 x.2 y.2

/-- T13: local initial coverage, normal-step matching and reconfiguration
    matching suffice for a global strong simulation. -/
theorem fiber_simulation (d : DynamicSystem G Local A R)
    (e : DynamicSystem H Abstract A R)
    (rel : (g : G) → (h : H) → Local g → Abstract h → Prop)
    (init : ∀ g s, d.initial g s →
      ∃ (h : H) (t : Abstract h), e.initial h t ∧ rel g h s t)
    (normal : ∀ (g : G) (h : H) (s s' : Local g) (t : Abstract h) (a : A),
      rel g h s t → d.normal g s a s' →
      ∃ t' : Abstract h, e.normal h t a t' ∧ rel g h s' t')
    (reconfig : ∀ (g g' : G) (h : H) (s : Local g) (s' : Local g')
      (t : Abstract h) (r : R), rel g h s t →
      d.structural g r g' → d.transfer g g' r s s' →
      ∃ (h' : H) (t' : Abstract h'), e.structural h r h' ∧
        e.transfer h h' r t t' ∧ rel g' h' s' t') :
    LTS.Simulation d.toLTS e.toLTS (FiberRel rel) := by
  constructor
  · intro x hx
    obtain ⟨h, t, ht, hr⟩ := init x.1 x.2 hx
    exact ⟨⟨h,t⟩, ht, hr⟩
  · intro x y a x' hr hs
    cases a with
    | inl a =>
      change d.NormalStep x a x' at hs
      obtain ⟨g, s, s', hx, hx', ht⟩ := hs
      subst x
      subst x'
      obtain ⟨h,t⟩ := y
      obtain ⟨t', ht', hr'⟩ := normal g h s s' t a hr ht
      exact ⟨⟨h,t'⟩, ⟨h,t,t',rfl,rfl,ht'⟩, hr'⟩
    | inr r =>
      change d.ReconfigStep x r x' at hs
      obtain ⟨h', t', hs', ht', hr'⟩ :=
        reconfig x.1 x'.1 y.1 x.2 x'.2 y.2 r hr hs.1 hs.2
      exact ⟨⟨h',t'⟩, ⟨hs',ht'⟩, hr'⟩

theorem fiber_trace_refines (d : DynamicSystem G Local A R)
    (e : DynamicSystem H Abstract A R)
    {rel : (g : G) → (h : H) → Local g → Abstract h → Prop}
    (sim : LTS.Simulation d.toLTS e.toLTS (FiberRel rel)) :
    d.toLTS.TraceRefines e.toLTS :=
  sim.trace_refines

end DynamicSystem

namespace LTS

variable {S T A : Type}

/-- The same transition rules, initialized at the actual cutover state. -/
def atState (b : LTS S A) (s : S) : LTS S A where
  initial := fun u => u = s
  step := b.step

-- Runtime substitution needs a related cutover state, not just model equivalence.
theorem bisimulation_at_states {b : LTS S A} {c : LTS T A}
    {rel : S → T → Prop} (h : Bisimulation b c rel)
    {s : S} {t : T} (hs : rel s t) :
    Bisimulation (b.atState s) (c.atState t) rel := by
  constructor
  · constructor
    · intro u hu
      change u = s at hu
      subst u
      exact ⟨t, rfl, hs⟩
    · exact h.forward.stepMatch
  · constructor
    · intro v hv
      change v = t at hv
      subst v
      exact ⟨s, rfl, hs⟩
    · exact h.backward.stepMatch

theorem cutover_trace_iff {b : LTS S A} {c : LTS T A}
    {rel : S → T → Prop} (h : Bisimulation b c rel)
    {s : S} {t : T} (hs : rel s t) (w : List A) :
    (b.atState s).FiniteTrace w ↔ (c.atState t).FiniteTrace w :=
  Bisimilar.trace_iff ⟨rel, bisimulation_at_states h hs⟩ w

end LTS
end Holarchy

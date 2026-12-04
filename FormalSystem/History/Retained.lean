import FormalSystem.System.Dynamic.Certified
import FormalSystem.Structure.Retention

set_option warningAsError true

namespace Holarchy

namespace CertifiedFamily

variable {G A R : Type}

/-- Each actual modeled step carries the selected structural identity
    correspondence. Ordinary transitions preserve the configuration,
    but may change observations. -/
inductive RetainedStep (F : CertifiedFamily G A R) :
    (x : DynamicState G F.Inner) → Sum A R →
    (y : DynamicState G F.Inner) →
    RootedStructure.Retention (F.component x.1).topology (F.component y.1).topology → Prop where
  | normal {g : G} {s t : F.Inner g} {a : A}
      (h : (F.component g).inner.step s a t) :
      RetainedStep F ⟨g,s⟩ (.inl a) ⟨g,t⟩
        (RootedStructure.Retention.identity (F.component g).topology)
  | reconfigure {g h : G} {s : F.Inner g} {t : F.Inner h} {r : R}
      (allowed : F.allowed g r h) (moved : F.transfer g h r s t) :
      RetainedStep F ⟨g,s⟩ (.inr r) ⟨h,t⟩ (F.retention g h r allowed)

namespace RetainedStep

variable {F : CertifiedFamily G A R}
variable {x y : DynamicState G F.Inner} {a : Sum A R}
variable {p : RootedStructure.Retention (F.component x.1).topology (F.component y.1).topology}

theorem step (h : RetainedStep F x a y p) : F.concrete.toLTS.step x a y := by
  cases h with
  | normal h => exact ⟨_,_,_,rfl,rfl,h⟩
  | reconfigure allowed moved => exact ⟨allowed,moved⟩

theorem of_step (h : F.concrete.toLTS.step x a y) :
    ∃ p, RetainedStep F x a y p := by
  cases a with
  | inl a =>
    obtain ⟨g,s,t,hx,hy,hs⟩ := h
    subst x
    subst y
    exact ⟨_,RetainedStep.normal (F := F) hs⟩
  | inr r =>
    obtain ⟨g,s⟩ := x
    obtain ⟨k,t⟩ := y
    have allowed : F.allowed g r k := h.1
    have moved : F.transfer g k r s t := h.2
    exact ⟨_,RetainedStep.reconfigure (F := F) allowed moved⟩

end RetainedStep

/-- A finite LTS run augmented by a composite retention witness. This
    is modeled conformance, not evidence of external event occurrence. -/
inductive RetainedRun (F : CertifiedFamily G A R) :
    (x : DynamicState G F.Inner) → List (Sum A R) →
    (y : DynamicState G F.Inner) →
    RootedStructure.Retention (F.component x.1).topology (F.component y.1).topology → Prop where
  | nil (x : DynamicState G F.Inner) :
      RetainedRun F x [] x (RootedStructure.Retention.identity (F.component x.1).topology)
  | cons {x y z : DynamicState G F.Inner} {a : Sum A R} {w : List (Sum A R)}
      {p : RootedStructure.Retention (F.component x.1).topology (F.component y.1).topology}
      {q : RootedStructure.Retention (F.component y.1).topology (F.component z.1).topology}
      (first : RetainedStep F x a y p) (tail : RetainedRun F y w z q) :
      RetainedRun F x (a :: w) z (p.compose q)

namespace RetainedRun

variable {F : CertifiedFamily G A R}
variable {x y : DynamicState G F.Inner} {w : List (Sum A R)}
variable {p : RootedStructure.Retention (F.component x.1).topology (F.component y.1).topology}

theorem run (h : RetainedRun F x w y p) : F.concrete.toLTS.Runs x w y := by
  induction h with
  | nil x => exact LTS.Runs.nil x
  | cons first _ ih => exact LTS.Runs.cons first.step ih

theorem of_run (h : F.concrete.toLTS.Runs x w y) :
    ∃ p, RetainedRun F x w y p := by
  induction h with
  | nil x => exact ⟨_,RetainedRun.nil x⟩
  | cons hs _ ih =>
    obtain ⟨p,hp⟩ := RetainedStep.of_step (F := F) hs
    obtain ⟨q,hq⟩ := ih
    exact ⟨p.compose q,RetainedRun.cons hp hq⟩

theorem exists_iff : (∃ p, RetainedRun F x w y p) ↔ F.concrete.toLTS.Runs x w y :=
  ⟨fun ⟨_,h⟩ => h.run,of_run⟩

theorem public_run (h : RetainedRun F x w y p) :
    F.public.toLTS.Runs (F.project x) w (F.project y) := by
  obtain ⟨z,hz,he⟩ := F.sound.match_run h.run (F.project x) rfl
  rw [← he] at hz
  exact hz

end RetainedRun

end CertifiedFamily

end Holarchy

import FormalSystem.Behavior.LTS
import Mathlib.Data.Rel
import Mathlib.Data.Set.Basic

set_option warningAsError true

namespace Holarchy

abbrev Belief (S : Type) := Set S

/-- Observations constrain the set of candidate states. This relation
    may be nondeterministic or non-injective. -/
structure ObservationModel (S O : Type) where
  compatible : S → O → Prop

namespace Belief

variable {S A O : Type}

def Sound (k : Belief S) (actual : S) : Prop := k actual

def Includes (small large : Belief S) : Prop :=
  small ⊆ large

def predict (b : LTS S A) (k : Belief S) (a : A) : Belief S :=
  Rel.image (fun s t => b.step s a t) k

def condition (m : ObservationModel S O) (k : Belief S) (o : O) : Belief S :=
  k ∩ {s | m.compatible s o}

def update (b : LTS S A) (m : ObservationModel S O)
    (k : Belief S) (a : A) (o : O) : Belief S :=
  condition m (predict b k a) o

theorem predict_sound (b : LTS S A) {k : Belief S} {s t : S} {a : A}
    (hk : k.Sound s) (hs : b.step s a t) :
    (predict b k a).Sound t :=
  ⟨s,hk,hs⟩

theorem condition_sound (m : ObservationModel S O)
    {k : Belief S} {s : S} {o : O}
    (hk : k.Sound s) (ho : m.compatible s o) :
    (condition m k o).Sound s :=
  ⟨hk,ho⟩

theorem update_sound (b : LTS S A) (m : ObservationModel S O)
    {k : Belief S} {s t : S} {a : A} {o : O}
    (hk : k.Sound s) (hs : b.step s a t) (ho : m.compatible t o) :
    (update b m k a o).Sound t :=
  condition_sound m (predict_sound b hk hs) ho

theorem predict_mono (b : LTS S A) {small large : Belief S}
    (incl : Includes small large) (a : A) :
    Includes (predict b small a) (predict b large a) := by
  change Rel.image (fun s t => b.step s a t) small ⊆
    Rel.image (fun s t => b.step s a t) large
  exact Rel.image_mono (fun s t => b.step s a t) incl

theorem condition_narrows (m : ObservationModel S O) (k : Belief S) (o : O) :
    Includes (condition m k o) k :=
  Set.inter_subset_left

theorem update_mono (b : LTS S A) (m : ObservationModel S O)
    {small large : Belief S} (incl : Includes small large) (a : A) (o : O) :
    Includes (update b m small a o) (update b m large a o) :=
  Set.inter_subset_inter_left {s | m.compatible s o} (predict_mono b incl a)

-- Existence and safety must be checked separately for every candidate.
def EnabledForAll (b : LTS S A) (k : Belief S) (a : A) : Prop :=
  ∀ s, k s → ∃ t, b.step s a t

def StepSafe (b : LTS S A) (k : Belief S) (a : A) (safe : S → Prop) : Prop :=
  ∀ s t, k s → b.step s a t → safe t

def RobustAction (b : LTS S A) (k : Belief S) (a : A)
    (permitted : S → A → Prop) (safe : S → Prop) : Prop :=
  (∃ s, k s) ∧ EnabledForAll b k a ∧
    (∀ s, k s → permitted s a) ∧ StepSafe b k a safe

theorem robust_action_actual (b : LTS S A) {k : Belief S}
    {a : A} {permitted : S → A → Prop} {safe : S → Prop} {s : S}
    (h : RobustAction b k a permitted safe) (hk : k.Sound s) :
    permitted s a ∧ (∃ t, b.step s a t) ∧
      (∀ t, b.step s a t → safe t) :=
  ⟨h.2.2.1 s hk,h.2.1 s hk,fun t ht => h.2.2.2 s t hk ht⟩

theorem robust_action_narrows (b : LTS S A)
    {small large : Belief S} {a : A}
    {permitted : S → A → Prop} {safe : S → Prop}
    (incl : Includes small large) (nonempty : ∃ s, small s)
    (h : RobustAction b large a permitted safe) :
    RobustAction b small a permitted safe :=
  ⟨nonempty,fun s hs => h.2.1 s (incl hs),
   fun s hs => h.2.2.1 s (incl hs),
   fun s t hs ht => h.2.2.2 s t (incl hs) ht⟩

end Belief

end Holarchy

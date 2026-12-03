import FormalSystem.AsyncReconfiguration

set_option warningAsError true

namespace Holarchy

namespace PartialMatch

variable {S T U : Type}

def reverse (p : PartialMatch S T) : PartialMatch T S where
  relates t s := p.relates s t
  forward := p.backward
  backward := p.forward

def compose (p : PartialMatch S T) (q : PartialMatch T U) : PartialMatch S U where
  relates s u := ∃ t, p.relates s t ∧ q.relates t u
  forward := by
    intro s u v h k
    obtain ⟨t,ht,hu⟩ := h
    obtain ⟨t',ht',hv⟩ := k
    have he := p.forward ht ht'
    subst t'
    exact q.forward hu hv
  backward := by
    intro s t u h k
    obtain ⟨v,hv,hu⟩ := h
    obtain ⟨v',hv',hu'⟩ := k
    have he := q.backward hu hu'
    subst v'
    exact p.backward hv hv'

-- Reversing a correspondence recovers exactly its retained domain.
-- A deleted identity is not made continuously retained by recreating it.
theorem roundtrip_iff (p : PartialMatch S T) (s t : S) :
    (p.compose p.reverse).relates s t ↔ s = t ∧ ∃ u, p.relates s u := by
  constructor
  · rintro ⟨u,hs,ht⟩
    exact ⟨p.backward hs ht,u,hs⟩
  · rintro ⟨rfl,u,hu⟩
    exact ⟨u,hu,hu⟩

theorem removed_not_retained_on_roundtrip (p : PartialMatch S T) (s : S)
    (h : p.Removed s) : ¬ (p.compose p.reverse).relates s s :=
  fun hr => h ((p.roundtrip_iff s s).mp hr).2

end PartialMatch

namespace RootedStructure.Retention

variable {X Y Z : RootedStructure}

def reverse (p : Retention X Y) : Retention Y X where
  vertex := p.vertex.reverse
  edge := p.edge.reverse
  root := p.root
  source := fun _ _ h => p.source _ _ h
  target := fun _ _ h => p.target _ _ h

def compose (p : Retention X Y) (q : Retention Y Z) : Retention X Z where
  vertex := p.vertex.compose q.vertex
  edge := p.edge.compose q.edge
  root := ⟨Y.root,p.root,q.root⟩
  source := by
    intro e e' h
    obtain ⟨m,hp,hq⟩ := h
    exact ⟨Y.graph.source m,p.source e m hp,q.source m e' hq⟩
  target := by
    intro e e' h
    obtain ⟨m,hp,hq⟩ := h
    exact ⟨Y.graph.target m,p.target e m hp,q.target m e' hq⟩

theorem roundtrip_root (p : Retention X Y) :
    (p.compose p.reverse).vertex.relates X.root X.root :=
  ⟨Y.root,p.root,p.root⟩

theorem roundtrip_vertex_iff (p : Retention X Y) (a b : X.graph.Vertex) :
    (p.compose p.reverse).vertex.relates a b ↔ a = b ∧ ∃ c, p.vertex.relates a c :=
  p.vertex.roundtrip_iff a b

theorem roundtrip_edge_iff (p : Retention X Y) (a b : X.graph.Edge) :
    (p.compose p.reverse).edge.relates a b ↔ a = b ∧ ∃ c, p.edge.relates a c :=
  p.edge.roundtrip_iff a b

end RootedStructure.Retention

namespace LTS

variable {S A : Type}

theorem runsWithin_append {b : LTS S A} {safe : S → Prop}
    {s t : S} {w : List A} (h : RunsWithin b safe s w t) :
    ∀ {u : S} {v : List A}, RunsWithin b safe t v u →
      RunsWithin b safe s (w ++ v) u := by
  induction h with
  | nil _ =>
    intro u v hv
    exact hv
  | cons hs step _ ih =>
    intro u v hv
    exact RunsWithin.cons hs step (ih hv)

def undoTrace (undo : A → A) : List A → List A
  | [] => []
  | a :: w => undoTrace undo w ++ [undo a]

-- Every actual safe forward step has a safe inverse, not merely some
-- chosen execution of the forward action.
def ReversibleWithin (b : LTS S A) (safe : S → Prop) (undo : A → A) : Prop :=
  ∀ s a t, safe s → safe t → b.step s a t → b.step t (undo a) s

theorem reverse_safe_run {b : LTS S A} {safe : S → Prop} {undo : A → A}
    (reversible : b.ReversibleWithin safe undo)
    {s t : S} {w : List A} (h : RunsWithin b safe s w t) :
    RunsWithin b safe t (undoTrace undo w) s := by
  induction h with
  | nil hs => exact RunsWithin.nil hs
  | @cons s m t a w hs step tail ih =>
    exact runsWithin_append ih
      (RunsWithin.cons tail.endpoints.1
        (reversible s a m hs tail.endpoints.1 step) (RunsWithin.nil hs))

theorem rollback_roundtrip {b : LTS S A} {safe : S → Prop} {undo : A → A}
    (reversible : b.ReversibleWithin safe undo)
    {s t : S} {w : List A} (h : RunsWithin b safe s w t) :
    RunsWithin b safe s (w ++ undoTrace undo w) s :=
  runsWithin_append h (reverse_safe_run reversible h)

-- Recovery requires an actual path in the allowed behavior.
-- It may terminate at a different state satisfying a declared goal.
def Recoverable (b : LTS S A) (safe : S → Prop) (start : S) (goal : S → Prop) : Prop :=
  ∃ w t, RunsWithin b safe start w t ∧ goal t

theorem recoverable_mono {b : LTS S A} {safe : S → Prop} {s : S}
    {goal next : S → Prop} (h : b.Recoverable safe s goal)
    (imp : ∀ t, goal t → next t) : b.Recoverable safe s next := by
  obtain ⟨w,t,hr,hg⟩ := h
  exact ⟨w,t,hr,imp t hg⟩

theorem exact_implies_observation_recovery {b : LTS S A} {safe : S → Prop}
    {s saved : S} {V : Type} (observe : S → V)
    (h : b.Recoverable safe s (fun t => t = saved)) :
    b.Recoverable safe s (fun t => observe t = observe saved) :=
  recoverable_mono h (fun _ he => congrArg observe he)

theorem inverse_recovery {b : LTS S A} {safe : S → Prop} {undo : A → A}
    (reversible : b.ReversibleWithin safe undo)
    {s t : S} {w : List A} (h : RunsWithin b safe s w t) :
    b.Recoverable safe t (fun u => u = s) :=
  ⟨undoTrace undo w,s,reverse_safe_run reversible h,rfl⟩

-- A policy supplies permissible recovery steps and a natural-number
-- progress measure. All its choices from a safe non-goal state preserve
-- safety and strictly decrease the measure.
structure RecoveryPolicy (b : LTS S A) (safe goal : S → Prop) where
  repair : S → A → S → Prop
  rank : S → Nat
  sound : ∀ s a t, repair s a t → b.step s a t
  enabled : ∀ s, safe s → ¬ goal s → ∃ a t, repair s a t
  progresses : ∀ s a t, safe s → ¬ goal s → repair s a t →
    safe t ∧ rank t < rank s

namespace RecoveryPolicy

variable {b : LTS S A} {safe goal : S → Prop}

def selected (p : RecoveryPolicy b safe goal) : LTS S A where
  initial := b.initial
  step s a t := ¬ goal s ∧ p.repair s a t

theorem selected_step (p : RecoveryPolicy b safe goal) {s t : S} {a : A}
    (h : p.selected.step s a t) : b.step s a t :=
  p.sound s a t h.2

theorem selected_run (p : RecoveryPolicy b safe goal)
    {s t : S} {w : List A} (h : RunsWithin p.selected safe s w t) :
    RunsWithin b safe s w t := by
  induction h with
  | nil hs => exact RunsWithin.nil hs
  | cons hs step _ ih => exact RunsWithin.cons hs (p.selected_step step) ih

-- Construct a finite safe recovery path, with a bound on its length.
-- The policy is assumed available; no scheduler fairness is inferred.
theorem bounded (p : RecoveryPolicy b safe goal) (n : Nat) :
    ∀ s, p.rank s ≤ n → safe s →
      ∃ w t, RunsWithin p.selected safe s w t ∧ goal t ∧ w.length ≤ n := by
  classical
  induction n with
  | zero =>
    intro s hn hs
    by_cases hg : goal s
    · exact ⟨[],s,RunsWithin.nil hs,hg,Nat.zero_le _⟩
    · obtain ⟨a,t,hr⟩ := p.enabled s hs hg
      have hlt := (p.progresses s a t hs hg hr).2
      omega
  | succ n ih =>
    intro s hn hs
    by_cases hg : goal s
    · exact ⟨[],s,RunsWithin.nil hs,hg,Nat.zero_le _⟩
    · obtain ⟨a,t,hr⟩ := p.enabled s hs hg
      obtain ⟨ht,hlt⟩ := p.progresses s a t hs hg hr
      have bound : p.rank t ≤ n := by omega
      obtain ⟨w,u,hw,hu,hlen⟩ := ih t bound ht
      refine ⟨a :: w,u,RunsWithin.cons hs ⟨hg,hr⟩ hw,hu,?_⟩
      simp only [List.length_cons]
      omega

theorem recover (p : RecoveryPolicy b safe goal) (s : S) (hs : safe s) :
    ∃ w t, RunsWithin b safe s w t ∧ goal t ∧ w.length ≤ p.rank s := by
  obtain ⟨w,t,hr,hg,hn⟩ := p.bounded (p.rank s) s (Nat.le_refl _) hs
  exact ⟨w,t,p.selected_run hr,hg,hn⟩

end RecoveryPolicy
end LTS
end Holarchy

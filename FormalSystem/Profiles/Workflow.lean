import FormalSystem.History.Event
import FormalSystem.Behavior.Liveness
import Mathlib.Data.Fintype.Card

set_option warningAsError true

namespace Holarchy

/-- A fixed workflow of one-shot completion roles. An edge points from
    prerequisite to dependent. The carrier is not a new ontology sort.
    Running, failure, retries and changing dependencies are separate profiles. -/
structure Workflow (T : Type) where
  precedes : T → T → Prop

namespace Workflow

variable {T : Type} [DecidableEq T]

def Ready (w : Workflow T) (done : Finset T) (a : T) : Prop :=
  a ∉ done ∧ ∀ p, w.precedes p a → p ∈ done

def Closed (w : Workflow T) (done : Finset T) : Prop :=
  ∀ a, a ∈ done → ∀ p, w.precedes p a → p ∈ done

def Complete (done : Finset T) : Prop :=
  ∀ a, a ∈ done

def toLTS (w : Workflow T) : LTS (Finset T) T where
  initial done := done = ∅
  step done a next := w.Ready done a ∧ next = insert a done

theorem step_preserves_closed (w : Workflow T) {s t : Finset T} {a : T}
    (closed : w.Closed s) (h : w.toLTS.step s a t) : w.Closed t := by
  change w.Ready s a ∧ t = insert a s at h
  intro x hx p hp
  rw [h.2] at hx ⊢
  rcases Finset.mem_insert.mp hx with he | hm
  · subst x
    exact Finset.mem_insert.mpr (Or.inr (h.1.2 p hp))
  · exact Finset.mem_insert.mpr (Or.inr (closed x hm p hp))

theorem closed_invariant (w : Workflow T) : w.toLTS.Invariant w.Closed := by
  apply LTS.invariant_induction
  · intro s hs a ha _ _
    change s = ∅ at hs
    simp [hs] at ha
  · intro s a t hc hs
    exact w.step_preserves_closed hc hs

-- Every reachable completion is justified by a label in the finite run,
-- or was already present in the starting state.
theorem run_mem_iff (w : Workflow T) {s t : Finset T} {xs : List T}
    (h : w.toLTS.Runs s xs t) (a : T) : a ∈ t ↔ a ∈ s ∨ a ∈ xs := by
  induction h with
  | nil _ => simp
  | @cons s u t x xs hs _ ih =>
    change w.Ready s x ∧ u = insert x s at hs
    rw [ih,hs.2]
    simp only [Finset.mem_insert,List.mem_cons]
    constructor
    · rintro ((he | hm) | hl)
      · exact Or.inr (Or.inl he)
      · exact Or.inl hm
      · exact Or.inr (Or.inr hl)
    · rintro (hm | he | hl)
      · exact Or.inl (Or.inr hm)
      · exact Or.inl (Or.inl he)
      · exact Or.inr hl

theorem run_fresh (w : Workflow T) {s t : Finset T} {xs : List T}
    (h : w.toLTS.Runs s xs t) : ∀ a, a ∈ xs → a ∉ s := by
  induction h with
  | nil _ =>
    intro a ha
    simp at ha
  | @cons s u t x xs hs _ ih =>
    change w.Ready s x ∧ u = insert x s at hs
    intro a ha
    rcases List.mem_cons.mp ha with he | hm
    · subst a
      exact hs.1.1
    · intro hin
      apply ih a hm
      rw [hs.2]
      exact Finset.mem_insert.mpr (Or.inr hin)

theorem run_nodup (w : Workflow T) {s t : Finset T} {xs : List T}
    (h : w.toLTS.Runs s xs t) : xs.Nodup := by
  induction h with
  | nil _ => simp
  | @cons s u t x xs hs tail ih =>
    change w.Ready s x ∧ u = insert x s at hs
    apply List.nodup_cons.mpr
    refine ⟨?_,ih⟩
    intro hm
    apply w.run_fresh tail x hm
    rw [hs.2]
    exact Finset.mem_insert.mpr (Or.inl rfl)

theorem ready_after_other (w : Workflow T) {s : Finset T} {a b : T}
    (ready : w.Ready s a) (different : a ≠ b) :
    w.Ready (insert b s) a := by
  constructor
  · intro h
    rcases Finset.mem_insert.mp h with he | hm
    · exact different he
    · exact ready.1 hm
  · intro p hp
    exact Finset.mem_insert.mpr (Or.inr (ready.2 p hp))

-- Distinct simultaneously ready activities can be completed in either
-- order and lead to the same completion state. This is not a claim
-- about arbitrary side effects or physical concurrency.
theorem independent_orders (w : Workflow T) {s : Finset T} {a b : T}
    (ha : w.Ready s a) (hb : w.Ready s b) (different : a ≠ b) :
    ∃ t, w.toLTS.Runs s [a,b] t ∧ w.toLTS.Runs s [b,a] t := by
  let t := insert b (insert a s)
  have eq : t = insert a (insert b s) := by
    change insert b (insert a s) = insert a (insert b s)
    ext x
    simp only [Finset.mem_insert,or_left_comm]
  refine ⟨t,?_,?_⟩
  · exact LTS.Runs.cons (t := insert a s) ⟨ha,rfl⟩
      (LTS.Runs.cons (t := t) ⟨w.ready_after_other hb (Ne.symm different),rfl⟩
        (LTS.Runs.nil t))
  · exact LTS.Runs.cons (t := insert b s) ⟨hb,rfl⟩
      (LTS.Runs.cons (t := t) ⟨w.ready_after_other ha different,eq⟩
        (LTS.Runs.nil t))

-- Well-founded prerequisites ensure some unfinished activity is ready.
-- No scheduler or occurrence premise is inferred by this existence proof.
omit [DecidableEq T] in
theorem ready_of_unfinished (w : Workflow T) (wf : WellFounded w.precedes)
    (done : Finset T) {a : T} (missing : a ∉ done) :
    ∃ b, w.Ready done b := by
  classical
  have go : ∀ x : T, x ∉ done → ∃ b, w.Ready done b := by
    intro x
    apply wf.induction x
    intro x ih hx
    by_cases all : ∀ p, w.precedes p x → p ∈ done
    · exact ⟨x,hx,all⟩
    · have predecessor : ∃ p, w.precedes p x ∧ p ∉ done := by
        by_contra h
        apply all
        intro p hp
        by_contra hn
        exact h ⟨p,hp,hn⟩
      obtain ⟨p,hp,hn⟩ := predecessor
      exact ih p hp hn
  exact go a missing

theorem enabled_of_incomplete (w : Workflow T) (wf : WellFounded w.precedes)
    {s : Finset T} (h : ¬ Complete s) : w.toLTS.Enabled s := by
  classical
  have missing : ∃ a, a ∉ s := by
    by_contra hn
    apply h
    intro a
    by_contra ha
    exact hn ⟨a,ha⟩
  obtain ⟨a,ha⟩ := missing
  obtain ⟨b,hb⟩ := w.ready_of_unfinished wf s ha
  exact ⟨b,insert b s,hb,rfl⟩

def remaining [Fintype T] (s : Finset T) : Nat :=
  (Finset.univ : Finset T).card - s.card

theorem rank_decreases [Fintype T] (w : Workflow T)
    {s t : Finset T} {a : T} (h : w.toLTS.step s a t) :
    remaining t < remaining s := by
  change w.Ready s a ∧ t = insert a s at h
  have hc : t.card = s.card + 1 := by
    rw [h.2,Finset.card_insert_of_not_mem h.1.1]
  have hb : t.card ≤ (Finset.univ : Finset T).card :=
    Finset.card_le_card (Finset.subset_univ t)
  unfold remaining
  omega

-- Finite, well-founded one-shot workflows finish on every initialized
-- execution. The bound counts modeled completion steps, not wall time.
theorem live [Fintype T] (w : Workflow T) (wf : WellFounded w.precedes) :
    w.toLTS.Live (Complete (T := T)) := by
  apply LTS.ranked_live w.toLTS (fun _ => True) Complete remaining
  · intro _ _
    trivial
  · intro s _ h
    exact w.enabled_of_incomplete wf h
  · intro _ _ _ _ _ h
    exact w.rank_decreases h

theorem completion_bound [Fintype T] (w : Workflow T)
    (wf : WellFounded w.precedes) (e : LTS.Execution w.toLTS) (hi : e.Initialized) :
    ∃ n, n ≤ (Finset.univ : Finset T).card ∧ Complete (e.state n) := by
  obtain ⟨n,_,hn,hg⟩ := e.ranked_eventually (fun _ => True) Complete remaining
    (fun _ => trivial) (fun _ _ h => w.enabled_of_incomplete wf h)
    (fun _ _ _ _ _ h => w.rank_decreases h) ((Finset.univ : Finset T).card) 0 (by
      change e.state 0 = ∅ at hi
      simp [remaining,hi])
  exact ⟨n,by omega,hg⟩

end Workflow

-- Role bindings project a fixed activity graph from Core. The snapshot
-- binds activity identities, classifications and directed dependency
-- relationships without identifying precedence with Part-of.
structure ActivityBinding (m : Model) (T : Type) where
  individual : T → m.Individual
  activityClass : m.Classification
  dependencyKind : m.Kind

namespace ActivityBinding

variable {m : Model} {T : Type}

def Matches (b : ActivityBinding m T) (w : Workflow T) (t : m.Time) : Prop :=
  Function.Injective b.individual ∧ b.dependencyKind ≠ m.partKind ∧
    (∀ a, m.individualExists (b.individual a) t ∧
      m.classified (.inl (b.individual a)) b.activityClass t) ∧
    (∀ a c, w.precedes a c ↔ ∃ q, m.relationshipExists q t ∧
      m.kind q = b.dependencyKind ∧
      m.endpoints q t = some [(b.individual a,t),(b.individual c,t)])

end ActivityBinding

namespace EventBinding

variable {m : Model} {E T : Type} [DecidableEq T]

-- Completion in an initially empty, occurrence-backed conforming log
-- entails a recorded event with the corresponding action label.
-- A bare finite trace is insufficient for this conclusion.
theorem completed_has_occurrence (b : EventBinding m E T) (w : Workflow T)
    {stateAt : m.Time → Finset T} {t u : m.Time} {log : List (E × m.Time)}
    (h : b.ConformingLog w.toLTS stateAt t log u)
    (initial : w.toLTS.initial (stateAt t)) {a : T}
    (completed : a ∈ stateAt u) :
    ∃ e ∈ log, b.action e.1 = a ∧ b.occursAt e.1 e.2 := by
  rcases (w.run_mem_iff h.2.to_run a).mp completed with hs | hm
  · change stateAt t = ∅ at initial
    simp [initial] at hs
  · obtain ⟨entry,he,eq⟩ := List.mem_map.mp hm
    change entry ∈ log.map (fun e => (b.action e.1,e.2)) at he
    obtain ⟨e,he',eq'⟩ := List.mem_map.mp he
    have ha : b.action e.1 = a := (congrArg Prod.fst eq').trans eq
    exact ⟨e,he',ha,h.1 e he'⟩

end EventBinding

end Holarchy

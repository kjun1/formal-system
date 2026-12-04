import FormalSystem.Behavior.Transaction
import FormalSystem.Examples.System.Dynamic.Certified

set_option warningAsError true

namespace Holarchy
namespace RecoveryExamples

open LTS
open DynamicCertifiedExamples

-- Both directions of the structural edit preserve the root and data.
-- Reversing an edit still requires an explicitly available transfer.
def reversibleFamily : CertifiedFamily Bool Bool Unit where
  component := configuration
  initial := (family false).initial
  allowed g _ h := g ≠ h
  retention g h _ _ := retainRoot (topology g) (topology h)
  transfer g h _ s t := value g s = value h t
  publicTransfer g h _ s t := value g s = value h t
  transferSound := fun _ _ _ _ _ _ he => he

abbrev Runtime := DynamicState Bool reversibleFamily.Inner

def oldState : Runtime := ⟨false,(5 : Nat)⟩
def newState : Runtime := ⟨true,(5,())⟩

def dataSafe (x : Runtime) : Prop := value x.1 x.2 = 5

def edit : Sum Bool Unit := .inr ()

theorem forward_edit : reversibleFamily.concrete.toLTS.step oldState edit newState :=
  ⟨by change false ≠ true; decide,rfl⟩

theorem inverse_edit : reversibleFamily.concrete.toLTS.step newState edit oldState :=
  ⟨by change true ≠ false; decide,rfl⟩

theorem structural_rollback :
    RunsWithin reversibleFamily.concrete.toLTS dataSafe oldState [edit,edit] oldState :=
  RunsWithin.cons rfl forward_edit (RunsWithin.cons rfl inverse_edit (RunsWithin.nil rfl))

def removal : RootedStructure.Retention (topology true) (topology false) :=
  retainRoot (topology true) (topology false)

def removedChild : (topology true).graph.Vertex :=
  (RootedStructure.leftChild RecursiveExamples.singletonTopology
    RecursiveExamples.singletonTopology).vertex ()

theorem child_removed : removal.vertex.Removed removedChild := by
  intro h
  obtain ⟨_,he⟩ := h
  have bad : (some (Sum.inl ()) : Option (Sum Unit Unit)) = none := he.1
  cases bad

-- The old configuration can be recreated without continuous retention
-- of the identities that were removed along the way.
theorem child_not_continuously_retained :
    ¬ (removal.compose removal.reverse).vertex.relates removedChild removedChild :=
  removal.vertex.removed_not_retained_on_roundtrip removedChild child_removed

theorem root_continuously_retained :
    (removal.compose removal.reverse).vertex.relates (topology true).root (topology true).root :=
  removal.roundtrip_root

-- The domain/codomain predicates retain their original existential meaning.
example {S T : Type} (p : PartialMatch S T) (s : S) (t : T) :
    (p.Removed s ↔ ¬ ∃ u, p.relates s u) ∧
      (p.Added t ↔ ¬ ∃ u, p.relates u t) :=
  ⟨Iff.rfl, Iff.rfl⟩

-- Lifting a correspondence keeps the two summands distinct.
example {S T U V : Type} (p : PartialMatch S T) (q : PartialMatch U V)
    (x : Sum S U) (y : Sum T V) :
    (p.sum q).relates x y ↔
      (match x, y with
       | .inl s, .inl t => p.relates s t
       | .inr u, .inr v => q.relates u v
       | _, _ => False) := by
  change Sum.LiftRel p.relates q.relates x y ↔ _
  cases x <;> cases y <;> simp

-- The optional lift adds only none-to-none, never a mixed correspondence.
example {S T : Type} (p : PartialMatch S T) (x : Option S) (y : Option T) :
    p.option.relates x y ↔
      (match x, y with
       | none, none => True
       | some s, some t => p.relates s t
       | _, _ => False) := by
  change Option.Rel p.relates x y ↔ _
  cases x <;> cases y
  · exact ⟨fun _ => True.intro, fun _ => Option.Rel.none⟩
  · constructor
    · intro h
      cases h
    · intro h
      exact False.elim h
  · constructor
    · intro h
      cases h
    · intro h
      exact False.elim h
  · constructor
    · intro h
      cases h with
      | some h => exact h
    · intro h
      exact Option.Rel.some h

-- A correspondence needs neither a total map nor an inhabited target.
theorem empty_target_correspondence :
    let p : PartialMatch Unit Empty :=
      { relates := fun _ _ => False
        forward := by
          intro _ _ _ h _
          exact False.elim h
        backward := by
          intro _ _ _ h _
          exact False.elim h }
    p.Removed () ∧ p.reverse.Added () ∧ ¬ Nonempty p.Matched ∧
      ¬ (p.compose p.reverse).relates () () := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨t,_⟩
    exact Empty.elim t
  · rintro ⟨t,_⟩
    exact Empty.elim t
  · rintro ⟨x⟩
    exact Empty.elim x.val.2
  · rintro ⟨t,_,_⟩
    exact Empty.elim t

def exactTransaction : Transaction Runtime (Sum Bool Unit) where
  base := reversibleFamily.concrete.toLTS
  commitOK := fun _ _ => True
  restored := fun saved now => now = saved
  repairAllowed := fun _ _ a _ => a = edit

theorem failed_edit_recoverable :
    (exactTransaction.repairModel oldState).Recoverable dataSafe newState
      (exactTransaction.restored oldState) :=
  ⟨[edit],oldState,RunsWithin.cons rfl ⟨inverse_edit,rfl⟩ (RunsWithin.nil rfl),rfl⟩

theorem exact_failure_recovery :
    ∃ (w : List (Sum Bool Unit)) (t : Runtime), RunsWithin exactTransaction.toLTS (fun x => dataSafe x.actual)
      (.failed oldState newState) (w.map TxLabel.repair ++ [.abort]) (.idle t) ∧ t = oldState :=
  exactTransaction.recover_then_abort oldState newState dataSafe failed_edit_recoverable

theorem exact_transaction_trace :
    exactTransaction.toLTS.FiniteTrace
      [.begin,.work edit,.fail,.repair edit,.abort] := by
  refine ⟨.idle oldState,.idle oldState,⟨rfl,rfl⟩,?_⟩
  exact Runs.cons (Transaction.Step.begin oldState)
    (Runs.cons (Transaction.Step.work forward_edit)
      (Runs.cons (Transaction.Step.fail oldState newState)
        (Runs.cons (Transaction.Step.repair inverse_edit rfl)
          (Runs.cons (Transaction.Step.abort rfl) (Runs.nil _)))))

-- A compensation preserves the externally visible bit but changes
-- the internal record. The original checkpoint cannot be recovered.
def compensationBase : LTS (Bool × Nat) Unit where
  initial := fun s => s = (false,0)
  step := fun s _ t => s = (true,1) ∧ t = (false,2)

def compensation : Transaction (Bool × Nat) Unit where
  base := compensationBase
  commitOK := fun _ _ => True
  restored := fun saved now => now.1 = saved.1
  repairAllowed := fun _ _ _ _ => True

theorem compensation_recovers_observation :
    compensation.toLTS.Runs (.failed (false,0) (true,1))
      [.repair (),.abort] (.idle (false,2)) :=
  Runs.cons (Transaction.Step.repair (show compensationBase.step (true,1) () (false,2)
    from ⟨rfl,rfl⟩) trivial)
    (Runs.cons (Transaction.Step.abort rfl) (Runs.nil _))

theorem compensation_not_exact :
    ¬ compensationBase.Recoverable (fun _ => True) (true,1) (fun t => t = (false,0)) := by
  intro h
  obtain ⟨w,t,hr,he⟩ := h
  have closed : ∀ s a u, s.2 ≠ 0 → compensationBase.step s a u → u.2 ≠ 0 := by
    intro s a u _ hs
    have hu : u = (false,2) := hs.2
    rw [hu]
    decide
  have keep : ∀ {s t : Bool × Nat} {w : List Unit},
      RunsWithin compensationBase (fun _ => True) s w t → s.2 ≠ 0 → t.2 ≠ 0 := by
    intro s t w run
    induction run with
    | nil _ => exact id
    | cons _ step _ ih => exact fun hs => ih (closed _ _ _ hs step)
  have notzero : t.2 ≠ 0 := keep hr (by decide)
  exact notzero (congrArg Prod.snd he)

-- A decreasing counter is a concrete recovery policy, with a finite
-- recovery bound established independently of a particular trace.
def countdown : LTS Nat Unit where
  initial := fun _ => True
  step := fun s _ t => s = t + 1

def countdownPolicy : RecoveryPolicy countdown (fun _ => True) (fun s => s = 0) where
  repair := countdown.step
  rank := id
  sound := fun _ _ _ h => h
  enabled := by
    intro s _ hn
    cases s with
    | zero => exact False.elim (hn rfl)
    | succ n => exact ⟨(),n,rfl⟩
  progresses := by
    intro s _ t _ _ h
    exact ⟨trivial,by change s = t + 1 at h; change t < s; omega⟩

theorem countdown_recovers (n : Nat) :
    ∃ w, RunsWithin countdown (fun _ => True) n w 0 ∧ w.length ≤ n := by
  obtain ⟨w,t,hr,ht,hlen⟩ := countdownPolicy.recover n trivial
  subst t
  exact ⟨w,hr,hlen⟩

end RecoveryExamples
end Holarchy

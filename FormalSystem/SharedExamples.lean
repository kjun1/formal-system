import FormalSystem.SharedComposition

set_option warningAsError true

namespace Holarchy
namespace SharedExamples

open LTS

def writer : LTS Bool Unit where
  initial := fun s => s = false
  step := fun _ _ t => t = true

def reader : LTS Bool Unit where
  initial := fun s => s = false
  step := fun s _ t => t = s

def independent : LTS (Bool × Bool) Unit :=
  syncProduct (fun _ => True) writer reader

def shared : LTS (SharedState (fun s : Bool => s) (fun s : Bool => s)) Unit :=
  sharedProduct (fun _ => True) writer reader (fun s => s) (fun s => s)

def initialShared : SharedState (fun s : Bool => s) (fun s : Bool => s) :=
  ⟨(false,false),rfl⟩

theorem shared_initial : shared.initial initialShared := ⟨rfl,rfl⟩

theorem independent_trace : independent.FiniteTrace [()] := by
  refine ⟨(false,false),(true,false),⟨rfl,rfl⟩,?_⟩
  exact Runs.cons (t := (true,false)) (Or.inl ⟨trivial,rfl,rfl⟩) (Runs.nil _)

-- Even compatible initial states and locally available synchronized
-- actions do not guarantee a compatible successor.
theorem shared_step_blocked
    {x y : SharedState (fun s : Bool => s) (fun s : Bool => s)}
    (hi : shared.initial x) (hs : shared.step x () y) : False := by
  change writer.initial x.val.1 ∧ reader.initial x.val.2 at hi
  change independent.step x.val () y.val at hs
  rcases hs with ⟨_,hw,hr⟩ | ⟨hn,_⟩
  · have hw' : y.val.1 = true := hw
    have hr' : y.val.2 = false := hr.trans hi.2
    have bad : true = false :=
      hw'.symm.trans (y.property.trans hr')
    cases bad
  · exact hn trivial

theorem shared_trace_blocked : ¬ shared.FiniteTrace [()] := by
  intro h
  obtain ⟨x,y,hi,hr⟩ := h
  cases hr with
  | cons hs _ => exact shared_step_blocked hi hs

def bothWrite : LTS (SharedState (fun s : Bool => s) (fun s : Bool => s)) Unit :=
  sharedProduct (fun _ => True) writer writer (fun s => s) (fun s => s)

def nextShared : SharedState (fun s : Bool => s) (fun s : Bool => s) :=
  ⟨(true,true),rfl⟩

theorem shared_write_exists : bothWrite.FiniteTrace [()] := by
  refine ⟨initialShared,nextShared,⟨rfl,rfl⟩,?_⟩
  exact Runs.cons (t := nextShared) (Or.inl ⟨trivial,rfl,rfl⟩) (Runs.nil nextShared)

-- A private transition of only one writer cannot change the shared value.
def privateWrites : LTS (SharedState (fun s : Bool => s) (fun s : Bool => s)) Unit :=
  sharedProduct (fun _ => False) writer writer (fun s => s) (fun s => s)

theorem private_shared_write_blocked :
    ¬ privateWrites.step initialShared () nextShared := by
  intro h
  rcases h with ⟨hf,_,_⟩ | ⟨_,h | h⟩
  · exact hf
  · have bad : true = false := h.2
    cases bad
  · have bad : true = false := h.2
    cases bad

-- Locally satisfiable initialization is weaker than global compatibility.
def initializedTrue : LTS Bool Unit where
  initial := fun s => s = true
  step := fun s _ t => t = s

theorem incompatible_initials :
    (∃ s, writer.initial s) ∧ (∃ t, initializedTrue.initial t) ∧
      ¬ (∃ x, (sharedProduct (fun _ : Unit => True) writer initializedTrue
        (fun s => s) (fun s => s)).initial x) := by
  refine ⟨⟨false,rfl⟩,⟨true,rfl⟩,?_⟩
  intro h
  obtain ⟨s,t,hs,ht,he⟩ :=
    (shared_initial_iff (fun _ : Unit => True) writer initializedTrue
      (fun s => s) (fun s => s)).mp h
  have bad : false = true := hs.symm.trans (he.trans ht)
  cases bad

end SharedExamples
end Holarchy

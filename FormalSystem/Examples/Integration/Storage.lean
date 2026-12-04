import FormalSystem.History.Event
import FormalSystem.Control.Feedback
import FormalSystem.Verification.Assessment
import FormalSystem.History.Versioning
import FormalSystem.Design.Allocation
import FormalSystem.Verification.Validation
import FormalSystem.Core.Binding

set_option warningAsError true

namespace Holarchy
namespace IntegratedStorage

inductive Node where
  | system | storage | controller | writeEvent
  deriving DecidableEq, Repr

abbrev StoreState := Bool × Bool

def cold : StoreState := (false,true)
def hot : StoreState := (true,true)

def contentAt (t : Nat) : StoreState := if t = 0 then cold else hot

def child (q : Bool) : Node := if q then .storage else .controller

def endpoint (q : Bool) (t : Nat) : List (Node × Nat) :=
  [(child q,t),(.system,t)]

def classify (x : Sum Node Bool) : Prop := x = .inl .writeEvent

def attributeValue (s : StoreState) (a : Bool) (x : Sum Node Bool) : Option Bool :=
  if x = .inl .storage then some (if a then s.2 else s.1) else none

-- The event individual can exist as a managed object at several times;
-- its occurrence at a particular time is specified separately.
def core : Model where
  Individual := Node
  Relationship := Bool
  Time := Nat
  Identifier := Sum Node Bool
  Kind := Unit
  Classification := Unit
  Attribute := Bool
  Value := fun _ => Bool
  id := fun x => x
  le := Nat.le
  existsAt := fun _ _ => True
  kind := fun _ => ()
  arity := fun _ => 2
  partKind := ()
  endpoints := fun q t => some (endpoint q t)
  classified := fun x _ _ => classify x
  attrValue := fun a x t => attributeValue (contentAt t) a x

theorem core_wellFormed : core.WellFormed := by
  constructor
  · intro _ _ h
    exact h
  · intro t
    exact Nat.le_refl t
  · intro _ _ h k
    exact Nat.le_antisymm h k
  · intro _ _ _ h k
    exact Nat.le_trans h k
  · intro q t _
    exact ⟨endpoint q t,rfl⟩
  · intro _
    change 0 < (2 : Nat)
    decide
  · intro q t es _ h
    change some (endpoint q t) = some es at h
    rw [← Option.some.inj h]
    rfl
  · intro _ _ _ _ _ _ _
    trivial
  · rfl
  · intro q t _ _
    exact ⟨child q,Node.system,rfl⟩

def rank : Node → Nat
  | .system => 1
  | _ => 0

theorem edge_rank (t : Nat) (a b : Node) (h : core.part t a b) :
    rank a < rank b := by
  obtain ⟨q,_,_,he⟩ := h
  change some (endpoint q t) = some [(a,t),(b,t)] at he
  cases q <;> cases a <;> cases b <;> simp_all [endpoint,child,rank]

theorem core_valid : core.HolarchyValid :=
  ⟨core_wellFormed,fun t i _ => ranked_acyclic rank (edge_rank t) i⟩

theorem storage_in_system (t : Nat) : core.activeScope t Node.system Node.storage :=
  ⟨trivial,Or.inr (Relation.TransGen.single ⟨true,trivial,rfl,rfl⟩)⟩

theorem controller_in_system (t : Nat) : core.activeScope t Node.system Node.controller :=
  ⟨trivial,Or.inr (Relation.TransGen.single ⟨false,trivial,rfl,rfl⟩)⟩

-- The fixed structural configuration retains identified relationships.
def graph : GraphBinding core Unit where
  activeIndividual := fun _ _ => True
  activeRelationship := fun _ _ => True
  kind := fun _ _ => ()
  endpointRefs := fun _ q => some [(child q,none),(Node.system,none)]

theorem graph_matches (t : Nat) : graph.Matches () t := by
  constructor
  · intro _
    exact Iff.rfl
  · intro _
    exact Iff.rfl
  · intro _ _
    rfl
  · intro q _
    change some [(child q,none),(Node.system,none)] =
      RelativeEndpoint.encode (m := core) t (some (endpoint q t))
    change some [(child q,none),(Node.system,none)] =
      some [RelativeEndpoint.normalize (m := core) t (child q,t),
        RelativeEndpoint.normalize (m := core) t (Node.system,t)]
    rw [RelativeEndpoint.normalize_current (m := core) t (child q),
      RelativeEndpoint.normalize_current (m := core) t Node.system]

-- The first field is stored; the second is an integrity flag.
-- Writing commits valid data. The uncontrolled action leaves state unchanged.
def plant : LTS StoreState (Sum Unit Unit) where
  initial := fun s => s = cold
  step := fun s a t => match a with
    | .inl _ => t = hot
    | .inr _ => t = s

def observation : ObservationModel StoreState StoreState where
  compatible := Eq

def integrity (s : StoreState) : Prop := s.2 = true

def goal (s : StoreState) : Prop := s.1 = true ∧ integrity s

def controller : FeedbackController StoreState Bool Unit Unit StoreState where
  initial := fun k permission => (∀ s, k s ↔ s = cold) ∧ permission = true
  choose := fun permission k _ => permission = true ∧ ∀ s, k s → integrity s
  observe := observation
  adapt := fun permission _ a _ => match a with
    | .inl _ => false
    | .inr _ => permission

abbrev ControlState := FeedbackState StoreState Bool
abbrev Label := Sum Unit Unit × StoreState

def closedLoop : LTS ControlState Label := controller.toLTS plant

def start : ControlState := ⟨cold,fun s => s = cold,true⟩

def writeLabel : Label := (.inl (),hot)

def finish : ControlState :=
  ⟨hot,Belief.update plant observation start.belief (.inl ()) hot,false⟩

def stateAt (t : Nat) : ControlState := if t = 0 then start else finish

theorem start_initial : closedLoop.initial start :=
  ⟨rfl,⟨fun _ => Iff.rfl,rfl⟩⟩

theorem initial_belief_sound : ∀ z, closedLoop.initial z →
    FeedbackController.Sound z := by
  intro z hz
  exact (hz.2.1 z.actual).mpr hz.1

theorem sound_reachable : closedLoop.Invariant FeedbackController.Sound :=
  controller.belief_invariant plant initial_belief_sound

theorem integrity_invariant : closedLoop.Invariant (fun z => integrity z.actual) := by
  apply controller.closed_loop_safe plant integrity
  · exact initial_belief_sound
  · intro s hs
    change s = cold at hs
    subst s
    rfl
  · intro _ _ _ _ s t _ hs
    change t = hot at hs
    subst t
    rfl
  · intro s _ t h hs
    change t = s at hs
    subst t
    exact h

theorem write_enabled (z : ControlState) :
    Belief.EnabledForAll plant z.belief (.inl ()) :=
  fun _ _ => ⟨hot,rfl⟩

theorem start_write : closedLoop.step start writeLabel finish := by
  refine ⟨⟨rfl,?_⟩,rfl,rfl,rfl,rfl⟩
  intro s hs
  change s = cold at hs
  subst s
  rfl

theorem finish_reachable : closedLoop.Reachable finish :=
  LTS.reachable_step (LTS.reachable_initial start_initial) start_write

theorem completed_write_goal {z y : ControlState} {o : StoreState}
    (hz : closedLoop.Reachable z) (hs : closedLoop.step z (.inl (),o) y) :
    goal y.actual := by
  have hi := integrity_invariant y (LTS.reachable_step hz hs)
  have hwrite : y.actual = hot := hs.2.1
  exact ⟨congrArg Prod.fst hwrite,hi⟩

theorem write_observation_goal {z y : ControlState} {o : StoreState}
    (hs : closedLoop.step z (.inl (),o) y) : goal o := by
  have he : y.actual = hot := hs.2.1
  have ho : y.actual = o := hs.2.2.1
  have hg : o = hot := ho.symm.trans he
  rw [hg]
  exact ⟨rfl,rfl⟩

-- The permissions are contextual. The controller checks its memory and
-- candidate states, not the unobserved actual state.
def authority : AuthorityModel Node Unit Bool where
  permitted := fun actor target _ permission =>
    actor = .controller ∧ target = .storage ∧ permission = true
  executable := fun actor target _ _ =>
    actor = .controller ∧ target = .storage

theorem chosen_robust {z : ControlState} (hz : closedLoop.Reachable z)
    (hc : controller.choose z.memory z.belief ()) :
    Belief.RobustAction plant z.belief (.inl ())
      (fun _ _ => authority.Admissible Node.controller Node.storage () z.memory)
      integrity := by
  refine ⟨⟨z.actual,sound_reachable z hz⟩,write_enabled z,?_,?_⟩
  · intro _ _
    exact ⟨⟨rfl,rfl,hc.1⟩,rfl,rfl⟩
  · intro s t _ hs
    change t = hot at hs
    subst t
    rfl

def metadata : MetadataBinding core StoreState where
  classified := fun _ x _ => classify x
  attrValue := fun a s x => attributeValue s a x

theorem actual_matches_content (t : Nat) : (stateAt t).actual = contentAt t := by
  by_cases ht : t = 0 <;> simp [stateAt,contentAt,ht,start,finish]

theorem metadata_matches (t : Nat) : metadata.Matches (stateAt t).actual t := by
  constructor
  · intro _ _ _
    exact Iff.rfl
  · intro a x _
    change attributeValue (stateAt t).actual a x = attributeValue (contentAt t) a x
    rw [actual_matches_content]

def intent : IntentModel Node Unit Unit Unit StoreState where
  hasPurpose := fun subject target _ _ => subject = .controller ∧ target = .system
  goalForPurpose := fun _ _ _ => True
  goal := fun _ _ => goal
  domain := fun _ _ => True

theorem purpose_associated : intent.AssociatedGoal Node.controller Node.system () () :=
  ⟨(),⟨rfl,rfl⟩,trivial⟩

def effect (r : Bool) (s : StoreState) : Prop :=
  if r then integrity s else s.1 = true

def requirements (r : Bool) : Requirement Node StoreState where
  target := .storage
  condition := fun _ => True
  required := effect r

def completed (s : StoreState) : Prop :=
  ∃ z y : ControlState, ∃ o : StoreState,
    closedLoop.Reachable z ∧ closedLoop.step z (.inl (),o) y ∧ y.actual = s

def design : DesignTrace Bool Bool Node Unit where
  refinedBy := Eq
  allocation := ⟨fun _ i => i = .storage⟩
  checkedBy := fun _ _ => True

theorem design_covered : design.Covered (fun _ => True) :=
  fun r _ => ⟨⟨Node.storage,r,rfl,rfl⟩,(),trivial⟩

theorem requirements_sufficient :
    Requirement.Sufficient requirements (fun _ => True) (intent.domain ()) (intent.goal () ()) := by
  intro s _ h
  exact ⟨h false trivial trivial,h true trivial trivial⟩

theorem completed_effect (r : Bool) {s : StoreState} (h : completed s) : effect r s := by
  obtain ⟨z,y,o,hz,hs,he⟩ := h
  subst s
  have hg := completed_write_goal hz hs
  cases r
  · exact hg.1
  · exact hg.2

theorem conforms : Requirement.ConformsAll requirements (fun _ => True) completed := by
  apply design.requirements_from_functions requirements (fun _ => True) effect
    (fun (i : Node) f s => i = Node.storage ∧ effect f s)
  · intro _ _ _ _
    exact ⟨Node.storage,rfl⟩
  · intro i f s hs ha
    exact ⟨ha,completed_effect f hs⟩
  · intro _ _ _ h
    exact h.2
  · intro r _ _ _ hf
    exact hf r rfl

theorem finish_completed : completed finish.actual :=
  ⟨start,finish,hot,LTS.reachable_initial start_initial,start_write,rfl⟩

theorem goal_contract : (Contract.mk (intent.domain ()) (intent.goal () ())).Nonvacuous completed :=
  ⟨Requirement.goal_contract requirements_sufficient conforms,
    ⟨finish.actual,finish_completed,trivial⟩⟩

theorem formally_adequate :
    Validation.FormallyAdequate requirements (fun _ => True) (intent.domain ()) (intent.goal () ()) :=
  ⟨requirements_sufficient,⟨finish.actual,trivial,conforms _ finish_completed⟩⟩

-- Reflect the completed logical goal into the attributes of the Core model.
def storedAt (t : Nat) : Prop :=
  core.attrValue false (.inl Node.storage) t = some true ∧
  core.attrValue true (.inl Node.storage) t = some true

theorem finish_goal_from_design : goal finish.actual :=
  Requirement.goal_guaranteed requirements_sufficient conforms _ finish_completed trivial

theorem completed_core_goal : storedAt (1 : Nat) := by
  have hm := metadata_matches 1
  have h0 := hm.attributes false (.inl Node.storage) trivial
  have h1 := hm.attributes true (.inl Node.storage) trivial
  have hg := finish_goal_from_design
  change attributeValue finish.actual false (.inl Node.storage) =
    core.attrValue false (.inl Node.storage) (1 : Nat) at h0
  change attributeValue finish.actual true (.inl Node.storage) =
    core.attrValue true (.inl Node.storage) (1 : Nat) at h1
  constructor
  · rw [← h0]
    change some finish.actual.1 = some true
    exact congrArg some hg.1
  · rw [← h1]
    change some finish.actual.2 = some true
    exact congrArg some hg.2

end IntegratedStorage
end Holarchy

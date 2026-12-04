import FormalSystem.Behavior.Shared
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Logic.Relation

set_option warningAsError true

namespace Holarchy
namespace LTS

variable {S T U V A K : Type}

-- Existential image of a state transition relation. The abstraction can
-- forget information and introduce runs that do not lift as a whole.
def stateImage (b : LTS S A) (f : S → U) : LTS U A where
  initial := Set.image f b.initial
  step := fun u a v => Relation.Map (fun s t => b.step s a t) f f u v

theorem stateImage_simulation (b : LTS S A) (f : S → U) :
    Simulation b (stateImage b f) (fun s u => f s = u) := by
  constructor
  · intro s hs
    exact ⟨f s,⟨s,hs,rfl⟩,rfl⟩
  · intro s u a t he hs
    exact ⟨f t,⟨s,t,hs,he,rfl⟩,rfl⟩

theorem stateImage_trace_refines (b : LTS S A) (f : S → U) :
    b.TraceRefines (stateImage b f) :=
  (stateImage_simulation b f).trace_refines

def StepLifts (b : LTS S A) (f : S → U) : Prop :=
  ∀ s a v, (stateImage b f).step (f s) a v →
    ∃ t, b.step s a t ∧ f t = v

theorem stateImage_bisimulation (b : LTS S A) (f : S → U)
    (lift : StepLifts b f) :
    Bisimulation b (stateImage b f) (fun s u => f s = u) := by
  refine ⟨stateImage_simulation b f,?_⟩
  constructor
  · intro u hu
    exact hu
  · intro u s a v he hs
    subst u
    exact lift s a v hs

-- Injectivity is sufficient for step lifting; it is not necessary.
theorem stepLifts_of_injective {S T A : Type} (b : LTS S A) (f : S → T)
    (inj : Function.Injective f) : StepLifts b f := by
  intro s a v h
  obtain ⟨x,y,hxy,hx,hy⟩ := h
  have he : x = s := inj hx
  subst x
  exact ⟨y,hxy,hy⟩

-- Abstraction of synchronized and shared-state composition.
theorem stateImage_sync_initial (H : A → Prop) (b : LTS S A) (c : LTS T A)
    (f : S → U) (g : T → V) (x : U × V) :
    (stateImage (syncProduct H b c) (Prod.map f g)).initial x ↔
      (syncProduct H (stateImage b f) (stateImage c g)).initial x := by
  constructor
  · intro h
    obtain ⟨s,hi,he⟩ := h
    exact ⟨⟨s.1,hi.1,congrArg Prod.fst he⟩,
      ⟨s.2,hi.2,congrArg Prod.snd he⟩⟩
  · intro h
    obtain ⟨⟨s,hs,he⟩,t,ht,hf⟩ := h
    exact ⟨(s,t),⟨hs,ht⟩,Prod.ext he hf⟩

theorem stateImage_sync_step_sound (H : A → Prop) (b : LTS S A) (c : LTS T A)
    (f : S → U) (g : T → V) {x y : U × V} {a : A}
    (h : (stateImage (syncProduct H b c) (Prod.map f g)).step x a y) :
    (syncProduct H (stateImage b f) (stateImage c g)).step x a y := by
  obtain ⟨s,t,hs,hx,hy⟩ := h
  have hx1 : f s.1 = x.1 := congrArg Prod.fst hx
  have hx2 : g s.2 = x.2 := congrArg Prod.snd hx
  have hy1 : f t.1 = y.1 := congrArg Prod.fst hy
  have hy2 : g t.2 = y.2 := congrArg Prod.snd hy
  rcases hs with ⟨hh,hb,hc⟩ | ⟨hh,hl | hr⟩
  · exact Or.inl ⟨hh,⟨s.1,t.1,hb,hx1,hy1⟩,⟨s.2,t.2,hc,hx2,hy2⟩⟩
  · exact Or.inr ⟨hh,Or.inl ⟨⟨s.1,t.1,hl.1,hx1,hy1⟩,
      hy2.symm.trans ((congrArg g hl.2).trans hx2)⟩⟩
  · exact Or.inr ⟨hh,Or.inr ⟨⟨s.2,t.2,hr.1,hx2,hy2⟩,
      hy1.symm.trans ((congrArg f hr.2).trans hx1)⟩⟩

-- For private actions a stuttering component needs a representative.
-- Surjectivity onto both chosen abstract carriers is sufficient.
theorem stateImage_sync_step_complete (H : A → Prop) (b : LTS S A) (c : LTS T A)
    (f : S → U) (g : T → V)
    (ontoF : Function.Surjective f) (ontoG : Function.Surjective g)
    {x y : U × V} {a : A}
    (h : (syncProduct H (stateImage b f) (stateImage c g)).step x a y) :
    (stateImage (syncProduct H b c) (Prod.map f g)).step x a y := by
  rcases h with ⟨hh,hb,hc⟩ | ⟨hh,hl | hr⟩
  · obtain ⟨s,s',hs,hx,hy⟩ := hb
    obtain ⟨t,t',ht,hx',hy'⟩ := hc
    exact ⟨(s,t),(s',t'),Or.inl ⟨hh,hs,ht⟩,
      Prod.ext hx hx',Prod.ext hy hy'⟩
  · obtain ⟨⟨s,s',hs,hx,hy⟩,he⟩ := hl
    obtain ⟨t,ht⟩ := ontoG x.2
    exact ⟨(s,t),(s',t),Or.inr ⟨hh,Or.inl ⟨hs,rfl⟩⟩,
      Prod.ext hx ht,Prod.ext hy (ht.trans he.symm)⟩
  · obtain ⟨⟨t,t',ht,hx,hy⟩,he⟩ := hr
    obtain ⟨s,hs⟩ := ontoF x.1
    exact ⟨(s,t),(s,t'),Or.inr ⟨hh,Or.inr ⟨ht,rfl⟩⟩,
      Prod.ext hs hx,Prod.ext (hs.trans he.symm) hy⟩

theorem stateImage_sync_simulation (H : A → Prop) (b : LTS S A) (c : LTS T A)
    (f : S → U) (g : T → V) :
    Simulation (stateImage (syncProduct H b c) (Prod.map f g))
      (syncProduct H (stateImage b f) (stateImage c g)) Eq := by
  constructor
  · intro x hx
    exact ⟨x,(stateImage_sync_initial H b c f g x).mp hx,rfl⟩
  · intro x y a z he hs
    subst y
    exact ⟨z,stateImage_sync_step_sound H b c f g hs,rfl⟩

theorem stateImage_sync_bisimulation (H : A → Prop) (b : LTS S A) (c : LTS T A)
    (f : S → U) (g : T → V)
    (ontoF : Function.Surjective f) (ontoG : Function.Surjective g) :
    Bisimulation (stateImage (syncProduct H b c) (Prod.map f g))
      (syncProduct H (stateImage b f) (stateImage c g)) Eq := by
  refine ⟨stateImage_sync_simulation H b c f g,?_⟩
  constructor
  · intro x hx
    exact ⟨x,(stateImage_sync_initial H b c f g x).mpr hx,rfl⟩
  · intro x y a z he hs
    subst y
    exact ⟨z,stateImage_sync_step_complete H b c f g ontoF ontoG hs,rfl⟩

-- Reuse the shared-state composition theorem when abstraction preserves
-- the common observation, rather than dropping compatibility constraints.
theorem stateImage_shared_simulation (H : A → Prop) (b : LTS S A) (c : LTS T A)
    (f : S → U) (g : T → V) (l : S → K) (r : T → K)
    (l' : U → K) (r' : V → K)
    (presL : ∀ s, l s = l' (f s)) (presR : ∀ t, r t = r' (g t)) :
    Simulation (sharedProduct H b c l r)
      (sharedProduct H (stateImage b f) (stateImage c g) l' r')
      (fun x y => ProdRel (fun s u => f s = u) (fun t v => g t = v) x.val y.val) := by
  apply simulation_shared H (stateImage_simulation b f) (stateImage_simulation c g)
  · intro s u h
    subst u
    exact presL s
  · intro t v h
    subst v
    exact presR t

theorem functional_simulation_sync {S T U V A : Type}
    (H : A → Prop) {b : LTS S A} {c : LTS T A}
    {b' : LTS U A} {c' : LTS V A} {f : S → U} {g : T → V}
    (h : Simulation b b' (fun s u => f s = u))
    (k : Simulation c c' (fun t v => g t = v)) :
    Simulation (syncProduct H b c) (syncProduct H b' c')
      (fun x y => Prod.map f g x = y) := by
  have sim := simulation_sync H h k
  constructor
  · intro x hx
    obtain ⟨y,hy,hr⟩ := sim.initialMatch x hx
    exact ⟨y,hy,Prod.ext hr.1 hr.2⟩
  · intro x y a z he hs
    have hr : ProdRel (fun s u => f s = u) (fun t v => g t = v) x y :=
      ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩
    obtain ⟨z',hz',hr'⟩ := sim.stepMatch x y a z hr hs
    exact ⟨z',hz',Prod.ext hr'.1 hr'.2⟩

end LTS
end Holarchy

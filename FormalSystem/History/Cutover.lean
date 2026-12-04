import FormalSystem.System.Dynamic.Observation

set_option warningAsError true

namespace Holarchy

namespace CertifiedFamily

variable {G A R V : Type}

/-- A finite, concrete sequence of actual cutover witnesses.
    Each step has both a permitted transfer and observation agreement.
    This deliberately excludes ordinary actions, which may change
    observations of retained individuals. The witness is Type-valued
    so its composite retention can be constructed without choice. -/
inductive CutoverChain (F : CertifiedFamily G A R) (views : F.ViewFamily V) :
    DynamicState G F.Inner → DynamicState G F.Inner → Type where
  | nil (x : DynamicState G F.Inner) : CutoverChain F views x x
  | cons {g h : G} {s : F.Inner g} {t : F.Inner h}
      {finish : DynamicState G F.Inner} (r : R)
      (allowed : F.allowed g r h) (moved : F.transfer g h r s t)
      (agrees : F.PreservesInner views g h r s t)
      (tail : CutoverChain F views ⟨h,t⟩ finish) :
      CutoverChain F views ⟨g,s⟩ finish

namespace CutoverChain

variable {F : CertifiedFamily G A R} {views : F.ViewFamily V}
def labels : {x y : DynamicState G F.Inner} →
    CutoverChain F views x y → List (Sum A R)
  | _, _, .nil _ => []
  | _, _, .cons r _ _ _ tail => .inr r :: labels tail

def combined : {x y : DynamicState G F.Inner} →
    CutoverChain F views x y →
      RootedStructure.Retention (F.component x.1).topology (F.component y.1).topology
  | _, _, .nil x => RootedStructure.Retention.identity (F.component x.1).topology
  | _, _, .cons r allowed _ _ tail =>
    (F.retention _ _ r allowed).compose (combined tail)

variable {x y : DynamicState G F.Inner}

theorem run (path : CutoverChain F views x y) :
    (F.restrictObserved views).concrete.toLTS.Runs x path.labels y := by
  induction path with
  | nil x => exact LTS.Runs.nil x
  | @cons g h s t _ r allowed moved agrees _ ih =>
    have step := (F.restricted_change_iff views g h r s t).mpr
      ⟨allowed,moved,agrees⟩
    exact LTS.Runs.cons step ih

theorem agreement (path : CutoverChain F views x y) :
    path.combined.ObservationsAgree
      (fun v => (views x.1).inner v x.2) (fun v => (views y.1).inner v y.2) := by
  induction path with
  | nil x =>
    intro v w hv
    change v = w at hv
    subst w
    rfl
  | cons r allowed _ agrees _ ih =>
    exact RootedStructure.Retention.compose_agreement
      (F.retention _ _ r allowed) _ (agrees allowed) ih

theorem public_agreement (path : CutoverChain F views x y) :
    path.combined.ObservationsAgree
      (fun v => (views x.1).outer v ((F.component x.1).project x.2))
      (fun v => (views y.1).outer v ((F.component y.1).project y.2)) := by
  intro v w hw
  exact ((views x.1).preserves v x.2).symm.trans
    ((path.agreement v w hw).trans ((views y.1).preserves w y.2))

theorem root_preserved (path : CutoverChain F views x y) :
    (views x.1).inner (F.component x.1).topology.root x.2 =
      (views y.1).inner (F.component y.1).topology.root y.2 :=
  path.agreement _ _ path.combined.root

end CutoverChain
end CertifiedFamily
end Holarchy

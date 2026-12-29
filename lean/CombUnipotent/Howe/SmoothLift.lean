import CombUnipotent.Howe.SmoothComparison

/-!
# A formula for the tower label of the full lift

The calculation can start with any representative of the source and
any normalized pair. In particular changing the entire simultaneous
choice of oscillators leaves the output labels unchanged.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis (Kind)
open Analysis.RootDensity Orbit Theory.GoodParameter Theory.GoodCoinvariant
open Analysis (CompletedTensor pureTensor Model)
open Analysis.Symplectic

variable (P : Choices) {s : Kind} {z w : Signs} (h : dual s z w)
  {x : Index} (hx : x ∈ (models P).valid s.dual w)
  (Q : SchrödingerPair (groupAt s z) (groupAt s.dual w))
  {X : Action (groupAt s.dual w).G}


theorem member {u : Kind} {v : Signs} (y : Index) (hy : y ∈ (tower P).cw u v) :
    CasselmanWallach (cover u v) (operators ((tower P).rep u v y)) ∧
    tag u v (label ((tower P).rep u v y)) = y :=
  model_spec _ _ hy

theorem tagged {u : Kind} {v : Signs} {Y : Action (groupAt u v).G}
    (a : CasselmanWallach (cover u v) (operators Y)) :
    tag u v (label Y) ∈ (tower P).cw u v := ⟨Y,a,rfl⟩

def chosen {u : Kind} {v : Signs} {Y : Action (groupAt u v).G}
    (a : CasselmanWallach (cover u v) (operators Y)) :
    Action.Match Y ((tower P).rep u v (tag u v (label Y))) :=
  (model_covers (cover u v) (tag u v) (tag_injective u v) a).some

include h hx in
theorem lift_label [PolynormableSpace ℂ X.V]
    (m : Action.Match X ((models P).rep s.dual w x)) :
    (tower P).lift s z w x = tag s z (label (Q.fullObject (operators X))) := by
  obtain ⟨_,e,_,_,he⟩ := lift_comparison P h hx Q m
  let j : Action.Match (Q.fullObject (operators X)) (output P s z w x) := matchOfEquiv e he
  exact (member P _ (closed P h hx)).2.symm.trans (congrArg (tag s z) (label_eq j).symm)

include h in
theorem lift_tagged [PolynormableSpace ℂ X.V]
    (a : CasselmanWallach (cover s.dual w) (operators X)) :
    (tower P).lift s z w (tag s.dual w (label X)) =
      tag s z (label (Q.fullObject (operators X))) :=
  lift_label P h (tagged P a) Q (chosen P a)

include h hx in
theorem lift_independent (P' : Choices) :
    (tower P).lift s z w x = (tower P').lift s z w x := by
  let X := (tower P).rep s.dual w x
  have a := member P x hx
  have : PolynormableSpace ℂ X.V := a.1.poly
  let m : Action.Match X X :=
    matchOfEquiv (ContinuousLinearEquiv.refl ℂ _) (fun _ _ ↦ rfl)
  exact (lift_label P h hx (P h) m).trans (lift_label P' h hx (P h) m).symm

include h in
theorem comparison_nonzero
    (a : CasselmanWallach (cover s.dual w) (operators X)) :
    Nontrivial (output P s z w (tag s.dual w (label X))).V ↔
      Nontrivial (LiftSpace Q.ω (operators X)) := by
  obtain ⟨_,e,_⟩ := lift_comparison P h (tagged P a) Q (chosen P a)
  exact ⟨fun _ ↦ e.symm.injective.nontrivial,fun _ ↦ e.injective.nontrivial⟩

end BMSZ.Howe.SmoothTower

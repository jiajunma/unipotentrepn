import CombUnipotent.Theory.JAMSRealLines
import CombUnipotent.Theory.GoodOscillatorAdjoint
import CombUnipotent.Analysis.OpenCellCompactOneParamAutomatic

/-! # The exact velocities of continuous matrix one-parameter subgroups -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Analysis BMSZ.Analysis.OpenCell.Compact BMSZ.Theory.GoodOscillator
open Filter Topology

theorem matrix_velocity_ambient {G : Type} [Group G] [TopologicalSpace G] {M : Type} [NormedRing M]
    [NormedAlgebra ℝ M] [FiniteDimensional ℝ M] (T : G →* M) (ht : Continuous T) {c : ℝ → G} (hc :
    Direction c) :
    ∃ x : M, HasDerivAt (T ∘ c) x 0 := by
  letI : CompleteSpace M := FiniteDimensional.completeSpace ℝ M
  obtain ⟨X, hX⟩ := OneParam.exponential (T ∘ c) (ht.comp hc.cont)
    (by simp [Function.comp_apply, hc.zero])
    (by
      intro a b
      simp only [Function.comp_apply, hc.add, map_mul])
  refine ⟨X, ?_⟩
  have hfun : T ∘ c = fun t : ℝ ↦ (realUnitExp (t • X)).val := by
    funext t
    exact hX t
  rw [hfun]
  exact real_exp_deriv X

theorem matrix_velocity_lift {G : Type} [Group G] [TopologicalSpace G] {M : Type} [NormedRing M]
    [NormedAlgebra ℝ M] [FiniteDimensional ℝ M] (T : G →* M) (V : Submodule ℝ M) (he : Exponentials
    T V) (X : V) :
    ∃ c : ℝ → G, Direction c ∧ HasDerivAt (T ∘ c) X.val 0 := by
  obtain ⟨c, hc, hTc⟩ := he X
  letI : CompleteSpace M := FiniteDimensional.completeSpace ℝ M
  refine ⟨c, hc, ?_⟩
  have hTc' : T ∘ c = fun t : ℝ => NormedSpace.exp (t • X.val) := by
    funext t
    exact hTc t
  rw [hTc']
  exact real_exp_deriv X.val

end BMSZ.Theory.Paper.JAMS.Family

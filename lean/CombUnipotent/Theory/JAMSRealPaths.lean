import CombUnipotent.Theory.JAMSRealLines
import CombUnipotent.Theory.JAMSDirections
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Real-linear matrix images of one-parameter subgroups -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis

theorem real_line {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] (A : R) :
    OpenCell.Compact.Direction (fun t : ℝ ↦ realUnitExp (t • A)) := by
  refine { cont := ?_, zero := ?_, add := ?_ }
  · exact real_exp_continuous.comp (continuous_id.smul continuous_const)
  · rw [zero_smul, real_exp_zero]
  · intro s t
    exact real_exp_add A s t

theorem directions_of_linear {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    [FiniteDimensional ℝ R] {n : ℕ} {m : Rˣ → Mat n} (r : R →ₗ[ℝ] Mat n) (h : ∀ g, m g = r g.val)
    (A : R) :
    r A ∈ directions m := by
  refine ⟨fun t => realUnitExp (t • A), ?_, ?_⟩
  · refine { cont := ?_, zero := ?_, add := ?_ }
    · exact real_exp_continuous.comp (continuous_id.smul continuous_const)
    · simp only [zero_smul, real_exp_zero]
    · intro s t
      exact real_exp_add A s t
  · intro i j
    let L : R →ₗ[ℝ] ℂ :=
      { toFun := fun a => r a i j
        map_add' := by
          intro a b
          simp [Matrix.add_apply]
        map_smul' := by
          intro s a
          simp [Matrix.smul_apply] }
    have hL := direction_coordinate (real_exp_deriv A) L.toContinuousLinearMap
    simpa [L, h] using hL

theorem matrix_path_direction {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    [FiniteDimensional ℝ R] {G : Type} [Group G] [TopologicalSpace G] {n : ℕ} {m : G → Mat n} (r :
    R →ₗ[ℝ] Mat n) (A : R) (c : ℝ → G) (hc : OpenCell.Compact.Direction c) (hm : ∀ t, m (c t) = r
    (realUnitExp (t • A)).val) :
    r A ∈ directions m := by
  refine ⟨c, hc, ?_⟩
  intro i j
  let L : R →ₗ[ℝ] ℂ :=
    { toFun := fun x ↦ r x i j
      map_add' := by
        intro x y
        simp [Matrix.add_apply]
      map_smul' := by
        intro a x
        simp [Matrix.smul_apply] }
  simpa [L, hm] using
    (direction_coordinate (real_exp_deriv A) L.toContinuousLinearMap)

end BMSZ.Theory.Paper.JAMS.Family

import CombUnipotent.Howe.TraceCoadjoint
import CombUnipotent.Analysis.ThetaCompactTypes
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Data.Fintype.Option
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import CombUnipotent.Unitary.UFBochnerTest
import CombUnipotent.Unitary.UFBochnerMajor
import CombUnipotent.Unitary.UFTestLower
import CombUnipotent.Unitary.UFTestContribution
import CombUnipotent.Unitary.UFTestTranslate
import CombUnipotent.Unitary.UFTestModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter BMSZ.Howe.Scale BMSZ.Analysis BMSZ.Analysis.Polar.Lie
open BMSZ.Analysis.RootDensity ClassicalSpace BMSZ.Analysis.SectionTen.InductionStep
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι κ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι] [Fintype κ] [DecidableEq κ]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

open Set BMSZ.Analysis.SectionTen.HarishChandra
variable {G K₀ E I : Type} [Group G] [Group K₀] [TopologicalSpace K₀]
  [IsTopologicalGroup K₀] [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E]
open MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω]

/-- Each weighted translate of the integrated action satisfies the same bound. -/
theorem frequency_bochner_point [CompleteSpace V] (U : G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (H : G → ℝ) (α : ℝ) (hH : ∀ g, 1 ≤ H g) (ha : 0 ≤ α) (hc : ∀ w : V, ‖P w‖ ≤ ‖w‖) (hm : ∀ g h, H (g*h) ≤ H g * H h) (μ : Measure Ω) (f : Ω → ℂ) (b : Ω → G) (v : V) (M : ℝ) (hi : Integrable f μ) (hM : (∫ t, ‖f t‖ ∂μ) ≤ M) (C : ℝ) (hC : 0 ≤ C) (hW : ∀ t, f t ≠ 0 → H (b t) ^ α ≤ C) (hI : Integrable (fun t => f t • U (b t) v) μ) (g : G) : compactTestTerm U P H α (∫ t, f t • U (b t) v ∂μ) g ≤ M * (C * compactTestNorm U P H α v) := by
  obtain ⟨L, hL⟩ := frequency_bochner_test U P H α hH g
  rw [← hL, ← L.integral_comp_comm hI]
  have hp := compactTestNorm_nonneg U P H α hH ha hc v
  apply frequency_bochner_major μ f _ M hi hM _ (mul_nonneg hC hp)
  intro t
  rw [map_smul, norm_smul, hL]
  by_cases ht : f t = 0
  · simp [ht]
  · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact (compactTestTerm_le U P H α hH ha hc (U (b t) v) g).trans
      ((compactTestNorm_translate U P H α hH ha hc hm (b t) v).trans
        (mul_le_mul_of_nonneg_right (hW t ht) hp))

end BMSZ.Theory.Paper.JAMS

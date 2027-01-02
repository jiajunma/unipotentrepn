import CombUnipotent.Howe.TraceCoadjoint
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Fintype.Option
import CombUnipotent.Unitary.UFSampleSelect
import CombUnipotent.Unitary.UFSampleTriangle
import CombUnipotent.Unitary.UFTestLower
import CombUnipotent.Unitary.UFOutputTest
import CombUnipotent.Unitary.UFTestModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter BMSZ.Howe.Scale BMSZ.Analysis BMSZ.Analysis.Polar.Lie
open BMSZ.Analysis.RootDensity ClassicalSpace BMSZ.Analysis.SectionTen.InductionStep
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι κ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι] [Fintype κ] [DecidableEq κ]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- Apply finite selection to the specified compact projection and inclusion. -/
theorem frequency_sample_units (S : ClassicalGroup) [CompleteSpace V] (U : S.G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (H : S.G → ℝ) (α : ℝ) (hH : ∀ g, 1 ≤ H g) (ha : 0 ≤ α) (hc : ∀ w : V, ‖P w‖ ≤ ‖w‖) (J : W →ₗᵢ[ℂ] V) (C : ℕ → ℝ) (hC : ∀ n, 0 ≤ C n) (A : Option ι → ℕ → W →ₗ[ℂ] W) (N : ℕ) (M K : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hA : ∀ j n, N ≤ n → ∀ y, ‖A j n y‖ ≤ M * ‖y‖) (hB : ∀ j n, N ≤ n → ∀ y, C n * compactTestNorm U P H α (J (A j n y)) ≤ K * (C n * compactTestNorm U P H α (J y))) (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0)) (hcmt : ∀ j k n, N ≤ n → ∀ y, ‖A j n (A k n y) - A k n (A j n y)‖ ≤ δ n * ‖y‖) (hsym : ∀ j n, N ≤ n → ∀ x y, ⟪A j n x,y⟫_ℂ = ⟪x,A j n y⟫_ℂ) (c : ℝ) (w : ℕ → W) (hw : ∀ n, ‖w n‖ = 1) (hw0 : Tendsto (fun n => C n * compactTestNorm U P H α (J (w n))) atTop (𝓝 0)) (hc0 : ∃ m, ∀ n, m ≤ n → c ≤ (⟪A none n (w n),w n⟫_ℂ).re) : ∃ (q : Option ι → ℝ) (k : ℕ → ℕ) (v : ℕ → W), c ≤ q none ∧ Tendsto k atTop atTop ∧ (∀ n, N ≤ k n) ∧ (∀ n, ‖v n‖ = 1) ∧ Tendsto (fun n => C (k n) * compactTestNorm U P H α (J (v n))) atTop (𝓝 0) ∧ ∀ j, Tendsto (fun n => A j (k n) (v n) - q j • v n) atTop (𝓝 0) := by
  exact frequency_sample_select
    (fun n y => C n * compactTestNorm U P H α (J y)) A N M K hM hK hA
    (fun n y => mul_nonneg (hC n) (compactTestNorm_nonneg U P H α hH ha hc (J y)))
    (frequency_sample_triangle S U P H α hH ha hc J C hC)
    (frequency_output_test S U P H α J C)
    hB δ hδ hcmt hsym c w hw hw0 hc0

end BMSZ.Theory.Paper.JAMS

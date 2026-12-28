import CombUnipotent.Theory.WavefrontGermTracePair

/-! # Integrating compact scalar expansions term by term -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Analysis.OpenCell Analysis.OpenCell.Frechet Analysis.OpenCell.Induction
open MeasureTheory Filter Topology
open scoped Classical

variable {K : Type} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K] (dk : Measure K) [IsFiniteMeasure dk]

theorem integrate_series {a : ℕ → ℂ} (ha : Summable (fun i ↦ ‖a i‖))
    {f : ℕ → K → ℂ} (hc : ∀ i, Continuous (f i))
    {M : ℝ} (hb : ∀ i k, ‖f i k‖ ≤ ‖a i‖ * M)
    {F : K → ℂ} (hs : ∀ k, HasSum (fun i ↦ f i k) (F k)) :
    HasSum (fun i ↦ ∫ k, f i k ∂dk) (∫ k, F k ∂dk) := by
  have hi (i) : Integrable (f i) dk :=
    (hc i).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hs' : Summable (fun i ↦ ∫ k, ‖f i k‖ ∂dk) := by
    apply Summable.of_nonneg_of_le
      (fun i ↦ integral_nonneg (fun _ ↦ norm_nonneg _)) _ ((ha.mul_right M).mul_left (dk.real Set.univ))
    intro i
    simpa only [integral_const,smul_eq_mul] using
      integral_mono (hi i).norm (integrable_const (‖a i‖ * M)) (hb i)
  rw [← show (fun k ↦ ∑' i, f i k) = F from funext fun k ↦ (hs k).tsum_eq]
  exact hasSum_integral_of_summable_integral_norm hi hs'

end BMSZ.Theory.WavefrontRow.Incidence.Germs

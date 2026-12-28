import CombUnipotent.Theory.WavefrontBranchMeasurable
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Approximation of open sets by nonnegative smooth tests -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem open_approximation {U : Set E} (hU : IsOpen U) (hK : IsCompact (closure U)) :
    ∃ f : ℕ → E → ℝ, (∀ n, ContDiff ℝ ∞ (f n) ∧ HasCompactSupport (f n) ∧
      Function.support (f n) ⊆ U ∧ ∀ x, f n x ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ μ : Measure E, Tendsto (fun n ↦ ∫⁻ x, ENNReal.ofReal (f n x) ∂μ) atTop (𝓝 (μ U)) := by
  obtain ⟨g,he,hg,hr⟩ := hU.exists_contDiff_support_eq (n := ⊤)
  let f : ℕ → E → ℝ := fun n x ↦ 1 - (1 - g x)^n
  have hb (x : E) : 1 - g x ∈ Set.Icc (0 : ℝ) 1 := by
    have hx := hr (Set.mem_range_self x)
    exact ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩
  have hs (n) : Function.support (f n) ⊆ U := by
    rw [← he]
    intro x hx h
    exact hx (by simp [f,show g x = 0 from h])
  have hd (n) : ContDiff ℝ ∞ (f n) :=
    contDiff_const.sub ((contDiff_const.sub hg).pow n)
  refine ⟨f,fun n ↦ ⟨hd n,HasCompactSupport.of_support_subset_isCompact hK
    ((hs n).trans subset_closure),hs n,fun x ↦ ?_⟩,fun μ ↦ ?_⟩
  · exact ⟨sub_nonneg.mpr (pow_le_one₀ (hb x).1 (hb x).2),
      sub_le_self _ (pow_nonneg (hb x).1 n)⟩
  rw [← lintegral_indicator_one hU.measurableSet]
  refine lintegral_tendsto_of_tendsto_of_monotone
    (fun n ↦ (ENNReal.continuous_ofReal.comp (hd n).continuous).aemeasurable)
    (Eventually.of_forall fun x m n hmn ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
  · exact ENNReal.ofReal_le_ofReal (sub_le_sub_left
      (pow_le_pow_of_le_one (hb x).1 (hb x).2 hmn) _)
  by_cases hx : x ∈ U
  · have hp : 0 < g x := lt_of_le_of_ne (hr (Set.mem_range_self x)).1
      (Ne.symm (show x ∈ Function.support g from he.symm ▸ hx))
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (hb x).1 (sub_lt_self (1 : ℝ) hp)
    simpa only [f,Set.indicator_of_mem hx,Pi.one_apply,sub_zero,ENNReal.ofReal_one]
      using ENNReal.tendsto_ofReal (tendsto_const_nhds (x := (1 : ℝ)) |>.sub h)
  have hv (n) : f n x = 0 := not_ne_iff.mp fun h ↦ hx (hs n h)
  simp [hv,hx]

end BMSZ.Theory.WavefrontRow.Incidence.Germs

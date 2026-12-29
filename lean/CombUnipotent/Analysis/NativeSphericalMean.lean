import CombUnipotent.Analysis.NativeMeanIntegral
import CombUnipotent.Analysis.NativeWeightIntegral

/-! # Exponentially weighted spherical means for nonpositive exponents -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open MeasureTheory Real BMSZ.Analysis.Positive Positive.ClassicalRoots

attribute [local instance] dk_compact dk_count

variable (A : ClassicalGroup)

/-- The constant absorbs the error in the triangle inequality before
taking the best comparison constant for the double average. -/
theorem decay_triangle {η : ℝ} (he : η ≤ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : A.G) (k : A.native.K),
      A.decay η (g⁻¹ * k * g) ≤ C * (A.decay η g)^2 := by
  obtain ⟨b,_,h⟩ := A.mass_triangle
  let t := -(A.sig.kind.mult / 2) * η
  have ht : 0 ≤ t :=
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (half_pos (Data.mult_pos _)).le) he
  refine ⟨exp (t*b), exp_pos _, fun g k ↦ ?_⟩
  specialize h g⁻¹ (k * g)
  have hk : A.native.coord (k * g) = A.native.coord g := by
    simpa using A.native.compact_coord k 1 g
  rw [A.mass_inverse, hk, ← mul_assoc] at h
  unfold decay
  rw [sq, ← exp_add, ← exp_add, exp_le_exp]
  apply (mul_le_mul_of_nonneg_left h ht).trans_eq
  unfold t
  ring

theorem spherical_weight_bound {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : Subgroup G} [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {dk : Measure K} [IsProbabilityMeasure dk] {Ξ Z : G → ℝ}
    (X : XiFormula dk Ξ) (hZ : Continuous Z)
    {C : ℝ} (hC : 0 < C) (g : G) (hb : ∀ k : K, Z (g⁻¹ * k * g) ≤ C * (Z g)^2) :
    (∫ k : K, C * (Z (g⁻¹ * k * g) * Ξ (g⁻¹ * k * g)) ∂dk) ≤ (C * (Z g * Ξ g))^2 := by
  have ht : Continuous (fun k : K ↦ g⁻¹ * k * g) := by fun_prop
  have hi : Integrable (fun k : K ↦ Ξ (g⁻¹ * k * g)) dk := compactMean_int (X.cont.comp ht)
  have ha : Integrable (fun k : K ↦ C * (Z (g⁻¹ * k * g) * Ξ (g⁻¹ * k * g))) dk :=
    compactMean_int (continuous_const.mul ((hZ.mul X.cont).comp ht))
  refine (integral_mono ha (hi.const_mul (C * (C * (Z g)^2))) ?_).trans_eq ?_
  · intro k
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hb k) (X.pos _).le) hC.le).trans_eq
        (mul_assoc _ _ _).symm
  rw [integral_const_mul, X.product, X.inv]
  ring

theorem damped_mean {η : ℝ} (he : η ≤ 0) :
    ∃ C : ℝ, 0 < C ∧ MeanMajorant (probability A.native.K) (fun g ↦ C * A.damped η g) := by
  obtain ⟨C,hC,hb⟩ := A.decay_triangle he
  refine ⟨C,hC,continuous_const.mul (A.damped_cont η),
    fun g ↦ mul_pos hC (A.damped_pos _ _), fun g s ↦ ?_, fun g ↦ ?_⟩
  · rw [compactPair, A.damped_compact]
  exact spherical_weight_bound A.native.formula (A.decay_cont η) hC g (hb g)

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup

import CombUnipotent.Analysis.SphericalMean

/-! # Uniform spherical domination after averaging both vectors -/

noncomputable section
namespace BMSZ.Analysis.Positive
open MeasureTheory Filter

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {dg : Measure G} [dg.IsHaarMeasure]
  {K : Subgroup G} [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {dk : Measure K} [IsProbabilityMeasure dk] {Ξ : G → ℝ}

/-- Average a matrix entry in both compact variables. -/
def kAverage (dk : Measure K) (κ κ' : C(K,ℂ)) (f : G → ℂ) (g : G) : ℂ :=
  ∫ k : K, ∫ l : K, star (κ k) * κ' l * f ((k:G)⁻¹ * g * l) ∂dk ∂dk

namespace XiFormula

theorem norm_average {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    {μ : Measure U} {ν : Measure V} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {p : U → ℝ} {q : V → ℝ} (hp : Integrable p μ) (hq : Integrable q ν)
    (f : U → V → ℂ) (C : ℝ) (h : ∀ x y, ‖f x y‖ ≤ C*((p x + q y)/2)) :
    ‖∫ x, ∫ y, f x y ∂ν ∂μ‖ ≤ C * (((∫ x, p x ∂μ) + ∫ y, q y ∂ν)/2) := by
  have hi := ((hp.add (integrable_const (∫ y, q y ∂ν))).div_const 2).const_mul C
  refine (norm_integral_le_of_norm_le hi (f := fun x ↦ ∫ y, f x y ∂ν) ?_).trans_eq ?_
  · refine Eventually.of_forall fun x ↦ ?_
    have hj := (((integrable_const (p x)).add hq).div_const 2).const_mul C
    refine (norm_integral_le_of_norm_le hj (Eventually.of_forall (h x))).trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_const_mul,integral_div,integral_add (integrable_const _) hq,integral_const]
    simp
  · simp only [Pi.add_apply]
    rw [integral_const_mul,integral_div,integral_add hp (integrable_const _),integral_const]
    simp

variable (X : XiFormula dk Ξ) {f h : G → ℂ}
include X

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [CompactSpace K] [BorelSpace K] [IsProbabilityMeasure dk] in
theorem cost_pair (dg : Measure G) [dg.IsHaarMeasure]
    (hf : Continuous f ∧ HasCompactSupport f) (hh : Continuous h ∧ HasCompactSupport h)
    (g : G) (k l : K) :
    ‖regCoeff dg f h ((k:G)⁻¹ * g * l)‖ ≤
      (cost dg Ξ f (g⁻¹*k) + cost dg Ξ h (g*l))/2 := by
  have a := X.regCoeff_le dg hf hh ((k:G)⁻¹ * g * l)
  rw [mul_inv_rev, mul_inv_rev,inv_inv,mul_assoc (k:G)⁻¹] at a
  rw [mul_assoc (k:G)⁻¹]
  exact a.trans_eq (by
    rw [← X.cost_left dg f l⁻¹ (g⁻¹*k),← X.cost_left dg h k⁻¹ (g*l)]
    rfl)

omit [T2Space G] in
/-- The input vectors need no K-finiteness. Only the two fixed
smoothing kernels enter the constant. -/
theorem average (dg : Measure G) [dg.IsHaarMeasure]
    (hf : Continuous f ∧ HasCompactSupport f) (hh : Continuous h ∧ HasCompactSupport h)
    (κ κ' : C(K,ℂ)) (g : G) :
    ‖kAverage dk κ κ' (regCoeff dg f h) g‖ ≤
      ‖κ‖ * ‖κ'‖ * ((energy dg f + energy dg h)/2) * Ξ g := by
  obtain ⟨hp,ep⟩ := X.mean dg hf g⁻¹
  obtain ⟨hq,eq⟩ := X.mean dg hh g
  refine (norm_average hp hq
    (fun k l ↦ star (κ k) * κ' l * regCoeff dg f h ((k:G)⁻¹ * g * l))
      (‖κ‖ * ‖κ'‖) ?_).trans_eq ?_
  · intro k l
    rw [norm_mul,norm_mul,norm_star]
    exact mul_le_mul (mul_le_mul (κ.norm_coe_le_norm _) (κ'.norm_coe_le_norm _)
      (norm_nonneg _) (norm_nonneg _)) (X.cost_pair dg hf hh g k l)
      (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  · rw [ep,eq,X.inv]
    ring

end XiFormula
end BMSZ.Analysis.Positive

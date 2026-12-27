import CombUnipotent.Analysis.WeakRegular
import CombUnipotent.Analysis.RegularPacketProof

/-!
# The compact support estimate in the CHH argument

First compare the local L² norm with the global Lᵖ norm by Hölder for
p/2 and its conjugate. Cauchy-Schwarz on the support of the test function
then introduces its energy. No division by the volume is necessary.
-/

noncomputable section
namespace BMSZ.Analysis.Positive
open MeasureTheory Filter

section
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [T2Space X]
  [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
  {p : ℝ} {D : Set X} {c : X → ℂ}

theorem compact_memLp {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E] {f : X → E}
    (hD : IsCompact D) (hf : Continuous f) (q : ENNReal) :
    MemLp f q (μ.restrict D) := by
  have : IsFiniteMeasure (μ.restrict D) := isFiniteMeasure_restrict.mpr hD.measure_lt_top.ne
  obtain ⟨C,hC⟩ := hD.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_mem hD.measurableSet).mono hC)

theorem chh_local (hp : 2 < p) (hc : Continuous c)
    (hi : Integrable (fun x ↦ ‖c x‖ ^ p) μ) (hD : IsCompact D) :
    Real.sqrt (∫ x in D, ‖c x‖ ^ 2 ∂μ) ≤
      (μ.real D) ^ (1/2 - 1/p) * (∫ x, ‖c x‖ ^ p ∂μ) ^ (1/p) := by
  let q := Real.conjExponent (p/2)
  have hq : (p/2).HolderConjugate q := Real.HolderConjugate.conjExponent (by linarith)
  have hpos : 0 < p := by linarith
  have : IsFiniteMeasure (μ.restrict D) := isFiniteMeasure_restrict.mpr hD.measure_lt_top.ne
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hq.symm
    (Eventually.of_forall fun _ ↦ zero_le_one)
    (Eventually.of_forall fun x ↦ sq_nonneg ‖c x‖)
    (memLp_const (1 : ℝ)) (compact_memLp μ hD (hc.norm.pow 2) _)
  have he (x : X) : (‖c x‖ ^ 2) ^ (p/2) = ‖c x‖ ^ p := by
    rw [← Real.rpow_two,← Real.rpow_mul (norm_nonneg _),mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  simp only [one_mul,Real.one_rpow,setIntegral_const,smul_eq_mul,mul_one,he] at h
  have h₀ : 0 ≤ ∫ x in D, ‖c x‖ ^ p ∂μ :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hD' : 0 ≤ μ.real D := measureReal_nonneg
  have ha : 1/q * (1/2) = 1/2 - 1/p := by
    have b := hq.inv_add_inv_eq_one
    rw [inv_div] at b
    rw [one_div q, show q⁻¹ = 1 - 2 / p by linarith]
    ring
  have hb : 1/(p/2) * (1/2) = 1/p := by ring
  refine (Real.sqrt_le_sqrt h).trans ?_
  rw [Real.sqrt_eq_rpow,Real.mul_rpow (Real.rpow_nonneg hD' _) (Real.rpow_nonneg h₀ _),
    ← Real.rpow_mul hD',← Real.rpow_mul h₀,ha,hb]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h₀
    (setIntegral_le_integral hi (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
    (by positivity)) (Real.rpow_nonneg hD' _)

end

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G]
  (dg : Measure G) [dg.IsHaarMeasure] {p : ℝ} {D : Set G} {f c : G → ℂ}

theorem chh_scalar (hp : 2 < p) (hc : Continuous c)
    (hi : Integrable (fun x ↦ ‖c x‖ ^ p) dg) (hD : IsCompact D)
    (hf : Continuous f) (hs : Function.support f ⊆ D) (y : G) :
    ‖∫ x, f x * c (y⁻¹ * x) ∂dg‖ ≤ Real.sqrt (energy dg f) *
      (dg.real D) ^ (1/2 - 1/p) * (∫ x, ‖c x‖ ^ p ∂dg) ^ (1/p) := by
  let h := fun x ↦ c (y⁻¹ * x)
  have hh : Continuous h := hc.comp (continuous_const.mul continuous_id)
  have h₁ : (∫ x, f x * c (y⁻¹ * x) ∂dg) = ∫ x in D, f x * h x ∂dg := by
    apply Eq.symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [show f x = 0 from not_ne_iff.mp fun hn ↦ hx (hs hn),zero_mul]
  have h₂ : (∫ x in D, ‖f x‖ ^ 2 ∂dg) = energy dg f := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp [show f x = 0 from not_ne_iff.mp fun hn ↦ hx (hs hn)]
  have h₃ := chh_local dg hp hh (hi.comp_mul_left y⁻¹) hD
  rw [show (∫ x, ‖h x‖ ^ p ∂dg) = ∫ x, ‖c x‖ ^ p ∂dg from
    integral_mul_left_eq_self (fun x ↦ ‖c x‖ ^ p) y⁻¹] at h₃
  have h₄ := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (compact_memLp dg hD hf _) (compact_memLp dg hD hh _)
  simp only [Real.rpow_two,h₂,← Real.sqrt_eq_rpow] at h₄
  rw [h₁,mul_assoc]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul]
  exact h₄.trans (mul_le_mul_of_nonneg_left h₃ (Real.sqrt_nonneg _))

end BMSZ.Analysis.Positive

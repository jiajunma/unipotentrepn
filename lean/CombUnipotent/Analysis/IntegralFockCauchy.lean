import CombUnipotent.Analysis.SchwartzCoordinates
import Mathlib.Analysis.Complex.CauchyIntegral

/-! # A Cauchy formula in a complete locally convex space via separating evaluations -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock.Cauchy
open MeasureTheory OpenCell.Frechet Real Complex
open scoped Classical

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [UniformSpace X]
  [IsUniformAddGroup X] [PolynormableSpace ℂ X] [CompleteSpace X]
  [FirstCountableTopology X]

/-- Integrate in the Fréchet topology. The evaluation formula then holds
for every continuous linear functional. -/
theorem weak {A : ℂ → X} (hA : Continuous A) (w : ℂ → ℂ)
    (hw : Continuous fun t ↦ w (circleMap 0 2 t)) :
    ∃ v : X, ∀ L : X →L[ℂ] ℂ, L v = ∮ z in C(0,2), w z • L (A z) := by
  let F (θ) := deriv (circleMap 0 2) θ • w (circleMap 0 2 θ) • A (circleMap 0 2 θ)
  have hF : Continuous F := by
    unfold F
    simp_rw [deriv_circleMap]
    exact ((continuous_circleMap 0 2).mul continuous_const).smul
      (hw.smul (hA.comp (continuous_circleMap 0 2)))
  let μ : Measure ℝ := volume.restrict (Set.Icc 0 (2*π))
  let : (uniformity X).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let : PseudoMetricSpace X := UniformSpace.pseudoMetricSpace X
  have hi : SummableIn μ F := SummableIn.of_bound hF.stronglyMeasurable
    (fun p hp ↦ ⟨_,(hp.comp hF).continuousOn.integrableOn_Icc,fun _ ↦ le_rfl⟩)
  refine ⟨hi.integral,fun L ↦ ?_⟩
  rw [circleIntegral_def_Icc,(hi.represents L).2]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by simp only [F,map_smul])

variable {E : Type*} {A : ℂ → X} {f : E → ℂ} {u : E → ℂ} {D : E → X →L[ℂ] ℂ}
  (sep : ∀ x y : X, (∀ i, D i x = D i y) → x = y)
  (hA : Continuous A)
  (eval : ∀ i z, D i (A z) = f i * Complex.exp (u i * z))

theorem one_mem : (1:ℂ) ∈ Metric.ball (0:ℂ) 2 := by
  rw [Metric.mem_ball,dist_zero_right,norm_one]
  norm_num

include sep hA eval

theorem value (L : X →L[ℂ] ℂ) :
    (∮ z in C(0,2), (z-1)⁻¹ • L (A z)) = (2 * π * I) • L (A 1) := by
  obtain ⟨v,hv⟩ := weak hA (fun z ↦ (z-1)⁻¹) (continuous_circleMap_inv (z := 0) (w := 1) (R := 2) one_mem)
  have he : v = (2 * π * I) • A 1 := by
    apply sep
    intro i
    rw [hv,map_smul]
    have hd : Differentiable ℂ fun z ↦ D i (A z) := by simp_rw [eval]; fun_prop
    exact hd.differentiableOn.circleIntegral_sub_inv_smul (w := 1) (c := 0) (R := 2) one_mem
  rw [← hv,he,map_smul]

theorem moment (L : X →L[ℂ] ℂ) (n : ℕ)
    (v : X) (hv : ∀ i, D i v = f i * u i ^ n) :
    (∮ z in C(0,2), (1 / (z-0) ^ (n+1)) • L (A z)) = (2*π*I / n.factorial) • L v := by
  have hw := continuous_circleMap_inv (z := 0) (w := 0) (R := 2) (Metric.mem_ball_self (by norm_num))
  obtain ⟨y,hy⟩ := weak hA (fun z ↦ 1/(z-0)^(n+1)) (by
    simp only [one_div,← inv_pow]
    exact hw.pow _)
  have he : y = (2*π*I / n.factorial) • v := by
    apply sep
    intro i
    rw [hy,map_smul,hv]
    have hd : Differentiable ℂ fun z ↦ D i (A z) := by simp_rw [eval]; fun_prop
    rw [hd.differentiableOn.circleIntegral_one_div_sub_center_pow_smul (by norm_num : (0:ℝ)<2) n]
    simp_rw [eval]
    rw [iteratedDeriv_const_mul_field _ (fun z ↦ Complex.exp (u i * z)),iteratedDeriv_cexp_const_mul]
    simp
  rw [← hy,he,map_smul]

theorem annihilate (L : X →L[ℂ] ℂ)
    (h : ∀ n : ℕ, ∃ v, L v = 0 ∧ ∀ i, D i v = f i * u i ^ n) : L (A 1) = 0 := by
  have hc : CircleIntegrable (fun z ↦ L (A z)) 0 2 :=
    (L.continuous.comp hA).continuousOn.circleIntegrable (by norm_num)
  have hs := hasSum_cauchyPowerSeries_integral hc (w := 1) (by norm_num)
  have hz (n : ℕ) : cauchyPowerSeries (fun z ↦ L (A z)) 0 2 n (fun _ ↦ 1) = 0 := by
    rw [cauchyPowerSeries_apply]
    obtain ⟨v,hL,hv⟩ := h n
    have he := moment sep hA eval L n v hv
    simp only [one_div,pow_succ,mul_inv,← inv_pow,hL,smul_zero] at he
    simp only [one_div,smul_smul,he,smul_zero]
  simp only [hz,zero_add,value sep hA eval L] at hs
  have hs' := hs.unique hasSum_zero
  have hn : (2*π*I:ℂ) ≠ 0 := by exact mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  rwa [inv_smul_smul₀ hn] at hs'

end BMSZ.Analysis.SectionTen.Moment.Fock.Cauchy

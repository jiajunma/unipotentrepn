import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import CombUnipotent.Analysis.PrincipalModelAN

/-!
# The parabolic modulus from the root coordinates
-/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Roots
open MeasureTheory MeasureTheory.Measure Real BMSZ.Analysis.Positive

theorem dilate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (s : ℝ) (y : E) (f : E → ℝ) :
    (∫ x, f (exp (-s) • x + y) ∂μ) = exp s ^ Module.finrank ℝ E * ∫ x, f x ∂μ := by
  rw [exp_neg]
  exact (integral_comp_inv_smul_of_nonneg μ (fun x ↦ f (x+y)) (exp_pos s).le).trans
    (congrArg (exp s ^ Module.finrank ℝ E * ·) (integral_add_right_eq_self f y))

theorem dimensions : Module.finrank ℝ Quat = 4 ∧ Module.finrank ℝ ℝ = 1 := by
  simp [Quat,Module.finrank_prod,Complex.finrank_real_complex]

theorem root_integral (s : ℝ) (y : Quat) (w : Quat → ℝ) (f : Quat → ℝ → ℝ) :
    (∫ x : Quat, ∫ z : ℝ, f (exp (-s) • x + y) (exp (-(2*s))*z + w x)
      ∂volume ∂horizontal) = exp (6*s) * ∫ x, ∫ z, f x z ∂volume ∂horizontal := by
  have h (x : Quat) : (∫ z : ℝ, f (exp (-s) • x + y) (exp (-(2*s))*z + w x)) =
      exp (2*s) * ∫ z : ℝ, f (exp (-s) • x + y) z := by
    simpa only [dimensions.2,pow_one,smul_eq_mul] using
      dilate volume (2*s) (w x) (f (exp (-s) • x + y))
  simp_rw [h]
  rw [integral_const_mul, dilate horizontal s y (fun x ↦ ∫ z : ℝ, f x z),dimensions.1,
    ← mul_assoc,← exp_natCast_mul,← exp_add]
  rw [show 2*s+(↑(4:ℕ))*s = 6*s by norm_num; ring]

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {B K : Subgroup G} {D : Frame B K} (R : Roots D) [MeasurableSpace B] [BorelSpace B]

theorem right (b : B) (f : B → ℝ) (hf : Continuous f) (hs : HasCompactSupport f) :
    (∫ a, f (a*b) ∂R.haar) = exp (6*D.u b) * ∫ a, f a ∂R.haar := by
  have hs' : HasCompactSupport (fun a ↦ f (a*b)) := by
    refine HasCompactSupport.intro
      ((show IsCompact (tsupport f) from hs).image (continuous_id.mul (continuous_const (y := b⁻¹)))) ?_
    intro a ha
    by_contra h
    exact ha ⟨a*b,subset_closure h,mul_inv_cancel_right a b⟩
  obtain ⟨⟨⟨s,y⟩,w⟩,rfl⟩ := R.an.surjective b
  rw [R.integral (fun a ↦ f (a * R.an ((s,y),w))) (hf.comp (continuous_id.mul continuous_const)) hs',R.coord,R.integral f hf hs]
  have h (t : ℝ) :
      (∫ x : Quat, ∫ z : ℝ, f (R.an ((t,x),z) * R.an ((s,y),w)) ∂volume ∂horizontal) =
        exp (6*s) * ∫ x : Quat, ∫ z : ℝ, f (R.an ((t+s,x),z)) ∂volume ∂horizontal := by
    simp_rw [R.mul,add_assoc (exp (-(2*s))*_) _ w]
    exact root_integral s y (fun x ↦ R.shear (exp (-s) • x) y + w)
      (fun x z ↦ f (R.an ((t+s,x),z)))
  simp_rw [h]
  rw [integral_const_mul]
  exact congrArg (exp (6*s) * ·) (integral_add_right_eq_self
    (fun t ↦ ∫ x : Quat, ∫ z : ℝ, f (R.an ((t,x),z)) ∂volume ∂horizontal) s)

variable [LocallyCompactSpace B]

include R in
theorem modulus (b : B) : (modularCharacter b : ℝ) = exp (6 * D.u b) := by
  have : IsHaarMeasure R.haar := R.isHaar
  obtain ⟨f,hs,hf,h₁⟩ := exists_continuous_nonneg_pos (1 : B)
  have h : 0 < ∫ a, f a ∂R.haar :=
    f.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hs hf h₁
  exact mul_right_cancel₀ h.ne'
    ((ANCoordinates.shifted R.haar f f.continuous hs b).symm.trans (R.right b f f.continuous hs))

include R in
theorem half (x : G) : D.weight x = exp (3 * D.height x) := by
  have h : D.weight x ^ 2 = exp (3 * D.height x) ^ 2 := by
    rw [D.weight_sq,R.modulus,sq,← exp_add,Frame.height]
    ring_nf
  exact le_antisymm (le_of_sq_le_sq h.le (exp_pos _).le)
    (le_of_sq_le_sq h.ge (D.weight_pos _).le)

end BMSZ.Analysis.Principal.Model.Roots

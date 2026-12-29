import CombUnipotent.Howe.Ball
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Real moments of a Euclidean ball

A single reflection reduces a real linear form to a fixed direction.
Scaling gives every even moment as a constant times a power of the
second moment. No choice of coordinates or dimension formula for the
constant is required.
-/

noncomputable section
namespace BMSZ.Howe.Radial
open MeasureTheory Module
open scoped InnerProductSpace

variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [MeasurableSpace A] [BorelSpace A] [FiniteDimensional ℝ A] (r : ℝ)

def scalar (x : A) (d : ℕ) : ℂ :=
  ∫ y : Ball A r, (⟪x, y.val⟫_ℝ : ℂ) ^ d ∂measure A r

theorem equal_norm {x y : A} (h : ‖x‖ = ‖y‖) (d : ℕ) : scalar r x d = scalar r y d := by
  let g : A ≃ₗᵢ[ℝ] A := (ℝ ∙ (x-y))ᗮ.reflection
  have hg : g x = y := Submodule.reflection_sub h
  rw [scalar, scalar, ← rotate r g (fun u ↦ (⟪y, u⟫_ℝ : ℂ) ^ d)]
  simp only [← hg, g.inner_map_map]

theorem scale {e : A} (he : ‖e‖ = 1) (x : A) (d : ℕ) :
    scalar r x d = (‖x‖ : ℂ) ^ d * scalar r e d := by
  have h : ‖x‖ = ‖‖x‖ • e‖ := by simp [norm_smul, he]
  rw [equal_norm r h d, scalar, scalar, ← integral_const_mul]
  simp only [real_inner_smul_left, Complex.ofReal_mul, mul_pow]

theorem second_ne_zero (hr : 0 < r) {e : A} (he : ‖e‖ = 1) : scalar r e 2 ≠ 0 := by
  have := finite A r
  have := full_support A r hr
  let v : Ball A r := ⟨r • e, by simp [Metric.mem_closedBall, norm_smul, he, abs_of_pos hr]⟩
  let f : Ball A r → ℝ := fun y ↦ ⟪e, y.val⟫_ℝ ^ 2
  have hc : Continuous f := (continuous_const.inner continuous_subtypeVal).pow _
  have hp : f v ≠ 0 := by simp [f, v, real_inner_smul_right, real_inner_self_eq_norm_sq, he, hr.ne']
  have ht : 0 < ∫ y, f y ∂measure A r :=
    hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (HasCompactSupport.of_compactSpace _) (fun _ ↦ sq_nonneg _) hp
  rw [scalar]
  simp_rw [← Complex.ofReal_pow, integral_complex_ofReal]
  exact Complex.ofReal_ne_zero.mpr ht.ne'

theorem real_coefficients (hr : 0 < r) (n : ℕ) :
    ∃ c : ℂ, ∀ L : Dual ℝ A,
      (∫ x : Ball A r, (L x.val : ℂ) ^ (2*n) ∂measure A r) =
        c * (∫ x : Ball A r, (L x.val : ℂ) ^ 2 ∂measure A r) ^ n := by
  cases subsingleton_or_nontrivial A with
  | inl h =>
    cases n with
    | zero =>
      refine ⟨∫ _x : Ball A r, (1 : ℂ) ∂measure A r, fun L ↦ ?_⟩
      simp
    | succ n =>
      refine ⟨0, fun L ↦ ?_⟩
      have hz (x : Ball A r) : L x.val = 0 := by rw [Subsingleton.elim x.val 0, map_zero]
      simp [hz]
  | inr h =>
    obtain ⟨z, hz⟩ := exists_ne (0 : A)
    let e := ‖z‖⁻¹ • z
    have he : ‖e‖ = 1 := by simp [e, norm_smul, hz]
    have hm := second_ne_zero r hr he
    refine ⟨scalar r e (2*n) / scalar r e 2 ^ n, fun L ↦ ?_⟩
    have : CompleteSpace A := FiniteDimensional.completeSpace ℝ A
    let φ : A →L[ℝ] ℝ := ⟨L, L.continuous_of_finiteDimensional⟩
    let x := (InnerProductSpace.toDual ℝ A).symm φ
    have hx (y : A) : L y = ⟪x, y⟫_ℝ := (InnerProductSpace.toDual_symm_apply (y := φ) (x := y)).symm
    simp_rw [hx]
    change scalar r x (2*n) = _ * scalar r x 2 ^ n
    rw [scale r he x (2*n), scale r he x 2, pow_mul, mul_pow, ← mul_assoc]
    field_simp

end BMSZ.Howe.Radial

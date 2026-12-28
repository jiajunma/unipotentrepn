import CombUnipotent.Theory.GoodIntegralSourceSmooth

/-! # Lipschitz control in the operator norm from scalarized smoothness -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Filter Topology Metric
open scoped Classical ContDiff

namespace Directional.Operator

variable {X A B : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [SeminormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] {f : X → A →L[ℝ] B}

/-- Uniform boundedness is applied to the first difference quotients,
including the zero quotient at the center. -/
theorem bounded (h : ∀ a, ContDiff ℝ ∞ (fun x ↦ f x a)) (x : X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ closedBall x 1, ‖f y - f x‖ ≤ C * ‖y - x‖ := by
  have := FiniteDimensional.proper ℝ X
  let U := closedBall x 1
  let T : U → A →L[ℝ] B := fun y ↦ ‖y.val - x‖⁻¹ • (f y.val - f x)
  have hx : x ∈ U := mem_closedBall_self zero_le_one
  have point (a : A) : ∃ C, ∀ y, ‖T y a‖ ≤ C := by
    obtain ⟨C,hC⟩ := (isCompact_closedBall x 1).exists_bound_of_continuousOn
      ((h a).continuous_fderiv (by simp)).continuousOn
    refine ⟨C,fun y ↦ ?_⟩
    have h₀ := (norm_nonneg _).trans (hC _ hx)
    have h₁ := (convex_closedBall x 1).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (h a).differentiable (by simp) z) hC hx y.property
    change ‖‖y.val - x‖⁻¹ • (f y.val a - f x a)‖ ≤ C
    simp only [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm]
    by_cases hy : y.val = x
    · simpa [hy] using h₀
    · exact (inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hy))).mpr
        (h₁.trans_eq (mul_comm _ _))
  obtain ⟨C,hC⟩ := banach_steinhaus (g := T) point
  refine ⟨C,(norm_nonneg _).trans (hC ⟨x,hx⟩),fun y hy ↦ ?_⟩
  by_cases he : y = x
  · simp [he]
  have hb := hC ⟨y,hy⟩
  simp only [T,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm] at hb
  exact ((inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr he))).mp hb).trans_eq
    (mul_comm _ _)

theorem continuous (h : ∀ a, ContDiff ℝ ∞ (fun x ↦ f x a)) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨C,_,hC⟩ := bounded h x
  apply continuousAt_of_locally_lipschitz zero_lt_one C
  intro y hy
  rw [dist_eq_norm,dist_eq_norm]
  exact hC y (mem_closedBall.mpr hy.le)

/-- The pointwise derivative is itself a bounded operator in the test variable. -/
theorem derivative (h : ∀ a, ContDiff ℝ ∞ (fun x ↦ f x a)) (x : X) :
    ∃ D : A →L[ℝ] X →L[ℝ] B, ∀ a, D a = fderiv ℝ (fun y ↦ f y a) x := by
  have hd (a) := (h a).differentiable (by simp) x
  let D : A →ₗ[ℝ] X →L[ℝ] B := {
    toFun := fun a ↦ fderiv ℝ (fun y ↦ f y a) x
    map_add' := fun a b ↦ by
      simp only [map_add]
      exact fderiv_add (hd a) (hd b)
    map_smul' := fun c a ↦ by
      simp only [map_smul,RingHom.id_apply]
      exact fderiv_const_smul (hd a) c }
  obtain ⟨C,h₀,hC⟩ := bounded h x
  have hb (a) : ‖D a‖ ≤ C * ‖a‖ := by
    apply (hd a).hasFDerivAt.le_of_lip' (by positivity)
    filter_upwards [closedBall_mem_nhds x zero_lt_one] with y hy
    calc
      _ ≤ ‖f y - f x‖ * ‖a‖ := (f y - f x).le_opNorm a
      _ ≤ C * ‖y - x‖ * ‖a‖ := mul_le_mul_of_nonneg_right (hC y hy) (norm_nonneg _)
      _ = _ := mul_right_comm _ _ _
  exact ⟨D.mkContinuous C hb,fun _ ↦ rfl⟩

end Directional.Operator

end BMSZ.Theory.GoodIntegral

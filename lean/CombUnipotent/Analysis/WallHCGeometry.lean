import CombUnipotent.Analysis.PrincipalWall

/-!
# The two flag lengths at a rank-two quaternionic wall

The expanding and contracting quaternionic rows have squared column
norms pᵢ,mᵢ. Only the real part of the mixed off-diagonal product is
needed to compute the two-column Gram determinant.
-/

noncomputable section
namespace BMSZ.Analysis.WallHC
open Real

/-- Polar variables of the first Shilov coordinate and the flag
direction. Write z for that coordinate, s = 1 + Re z, r = |Im z|. -/
structure Flag where
  s : ℝ
  r : ℝ
  b : ℝ
  s₀ : 0 ≤ s
  s₂ : s ≤ 2
  r₀ : 0 ≤ r
  r₁ : r ≤ 1
  b₀ : 0 ≤ b
  b₁ : b ≤ 1
  p₀ : ℝ
  p₁ : ℝ
  m₀ : ℝ
  m₁ : ℝ
  cross : ℝ
  expanding : p₀ + p₁ = s/2
  contracting : m₀ + m₁ = 1 - s/2
  direction : p₀ = s*b/2
  mixed : p₀*m₀ + p₁*m₁ + 2*cross = r^2/4
  mpos : 0 ≤ m₀
  column : p₀ + m₀ ≤ 1

namespace Flag
variable (F : Flag)

def lengthSq (t : ℝ) : ℝ := 1 + (exp (2*t)-1)*F.p₀ + (exp (-2*t)-1)*F.m₀

def volumeSq (t : ℝ) : ℝ :=
  let u := exp (2*t)-1
  let v := exp (-2*t)-1
  F.lengthSq t * (1 + u*F.p₁ + v*F.m₁) -
    (u^2*F.p₀*F.p₁ + v^2*F.m₀*F.m₁ + 2*u*v*F.cross)

theorem gram (t : ℝ) :
    F.volumeSq t = (exp (-t) + sinh t * F.s)^2 + (sinh t * F.r)^2 := by
  let u := exp (2*t)-1
  let v := exp (-2*t)-1
  have he : F.volumeSq t =
      (1+u*(F.p₀+F.p₁)) * (1+v*(F.m₀+F.m₁)) -
        u*v*(F.p₀*F.m₀ + F.p₁*F.m₁ + 2*F.cross) := by
    unfold volumeSq lengthSq u v
    ring
  rw [he, F.expanding,F.contracting,F.mixed]
  have hu : u = 2 * exp t * sinh t := by
    rw [sinh_eq, show u = exp (t+t)-1 by rw [← two_mul], exp_add]
    have hx : exp t * exp (-t) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
    linear_combination hx
  have hv : v = -2 * exp (-t) * sinh t := by
    rw [sinh_eq, show v = exp (-t + -t)-1 by unfold v; ring_nf, exp_add]
    have hx : exp t * exp (-t) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
    linear_combination hx
  have hx : exp t * exp (-t) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
  rw [hu,hv]
  have he' : 1 + 2 * exp t * sinh t * (F.s / 2) =
      exp t * (exp (-t) + sinh t * F.s) := by linear_combination -hx
  have hv' : 1 + -2 * exp (-t) * sinh t * (1 - F.s / 2) =
      exp (-t) * (exp (-t) + sinh t * F.s) := by
    rw [sinh_eq]
    linear_combination -hx
  rw [he',hv']
  linear_combination ((exp (-t) + sinh t * F.s)^2 + (sinh t * F.r)^2) * hx

theorem length_lower {t : ℝ} (ht : 0 ≤ t) :
    exp (-2*t) ≤ F.lengthSq t ∧ exp (2*t) * (F.s * F.b/2) ≤ F.lengthSq t := by
  have hp : 0 ≤ F.p₀ := F.direction.symm ▸ div_nonneg (mul_nonneg F.s₀ F.b₀) (by norm_num)
  have h₁ : exp (-2*t) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have h₂ : exp (-2*t) ≤ exp (2*t) := exp_le_exp.mpr (by linarith)
  unfold lengthSq
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr h₂) hp,
      mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr F.column)]
  · rw [← F.direction]
    nlinarith [mul_nonneg (exp_pos (-2*t)).le F.mpos,F.column]

theorem volume_lower {t : ℝ} (ht : 0 ≤ t) {v : ℝ} (hv : 0 < v) (he : v^2 = F.volumeSq t) :
    exp (-t) ≤ v ∧ sinh t * F.r ≤ v := by
  rw [F.gram] at he
  have hs : 0 ≤ sinh t := by rw [sinh_eq]; exact div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (by linarith))) (by norm_num)
  have hsr := mul_nonneg hs F.r₀
  have hss := mul_nonneg hs F.s₀
  exact ⟨by nlinarith [sq_nonneg (sinh t * F.r),exp_pos (-t)],
    by nlinarith [sq_nonneg (exp (-t) + sinh t * F.s)]⟩

end Flag
end BMSZ.Analysis.WallHC

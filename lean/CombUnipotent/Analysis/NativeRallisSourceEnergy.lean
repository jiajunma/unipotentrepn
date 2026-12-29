import CombUnipotent.Analysis.NativeRallisSourceDiagonal

/-! # Absorbing the symmetric part of a first derivative -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open BMSZ.Howe.Scale OpenCell OpenCell.Compact Filter Topology
open scoped Classical Matrix.Norms.Operator SchwartzMap

namespace SourceNorms
open _root_.BMSZ.Analysis.Positive
open scoped ComplexConjugate

variable {E : Type} [AddCommGroup E] [Module ℂ E]
  {p : Seminorm ℂ E} {J : Form E}

theorem polarized_squares (hj : ∀ x, J x x = ↑((p x)^2)) (x y : E) (r : ℝ) :
    (p ((r:ℂ) • x + y))^2 + (p ((r:ℂ) • x - y))^2 =
      2 * (r^2 * (p x)^2 + (p y)^2) := by
  have he (z : E) : (p z)^2 = (J z z).re := by rw [hj,Complex.ofReal_re]
  simp only [he,map_add,map_sub,map_smulₛₗ,RingHom.id_apply,LinearMap.smul_apply,
    LinearMap.add_apply,LinearMap.sub_apply,smul_eq_mul,Complex.conj_ofReal,
    Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul]
  ring

theorem polarized_derivative (D : E →ₗ[ℂ] E) (x y : E) (r : ℝ) :
    (J ((r:ℂ) • x + y) (D ((r:ℂ) • x + y))).re -
      (J ((r:ℂ) • x - y) (D ((r:ℂ) • x - y))).re =
      2 * r * ((J x (D y)).re + (J y (D x)).re) := by
  simp only [map_add,map_sub,map_smulₛₗ,RingHom.id_apply,LinearMap.smul_apply,
    LinearMap.add_apply,LinearMap.sub_apply,smul_eq_mul,Complex.conj_ofReal,
    Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul]
  ring

theorem energy {C : ℝ} (hC : 0 ≤ C) (D : E →ₗ[ℂ] E) (hj : ∀ x, J x x = ↑((p x)^2))
    (hd : ∀ z, |(J z (D z)).re| ≤ C * (p z)^2) (x : E) :
    (p (D x))^2 ≤ 2 * C * (2 * (1+C)) * (p x)^2 - 2 * (J x (D (D x))).re := by
  let r := 2 * (1 + C)
  have hr : 0 < r := by unfold r; positivity
  have h := sub_le_sub (abs_le.mp (hd ((r:ℂ) • x + D x))).2
    (abs_le.mp (hd ((r:ℂ) • x - D x))).1
  rw [polarized_derivative,sub_neg_eq_add,← mul_add,polarized_squares hj,hj,
    Complex.ofReal_re] at h
  have hs : 2 * C * (p (D x))^2 ≤ r * (p (D x))^2 :=
    mul_le_mul_of_nonneg_right (by unfold r; linarith) (sq_nonneg _)
  change _ ≤ 2 * C * r * (p x)^2 - _
  apply le_of_mul_le_mul_left _ hr
  linarith only [h,hs]

end SourceNorms
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange

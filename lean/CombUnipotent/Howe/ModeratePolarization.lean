import CombUnipotent.Howe.ModerateFamily

/-!
# Polarizing the error in skew symmetry

A diagonal derivative estimate in a separating Hilbert norm
gives a uniform bilinear estimate. The zero constant gives
exact skew symmetry on compact directions.
-/

noncomputable section
namespace BMSZ.Howe.Moderate
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.Positive Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open Theory.GoodIntegral.Generation Theory.GoodOscillator
open Sobolev Filter Topology
open scoped Classical InnerProductSpace ComplexConjugate

variable {E : Type} [AddCommGroup E] [Module ℂ E] {p : Seminorm ℂ E}
  {J : Form E} (hJ : ∀ x, J x x = ↑((p x)^2))
variable {D : Module.End ℂ E} {C : ℝ}
  (hc : 0 ≤ C) (h : ∀ x, |(J x (D x)).re| ≤ C * (p x)^2)

include hJ hc h

theorem defect_equal {x y : E} (e : p x = p y) :
    |(J (D x) y).re + (J x (D y)).re| ≤ 6 * C * (p y)^2 := by
  have hxy := (h (x+y)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (apply_nonneg p _) (map_add_le_add p x y) 2) hc)
  rw [e] at hxy
  simp only [map_add,LinearMap.add_apply,Complex.add_re] at hxy
  rw [pair_symm hJ (D x) y]
  have h₁ := abs_le.mp (h x)
  rw [e] at h₁
  have h₂ := abs_le.mp (h y)
  obtain ⟨a,b⟩ := abs_le.mp hxy
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem defect_bound (hi : ∀ x, p x = 0 → x = 0) : Defect p J D (6 * C) := by
  intro x y
  by_cases hx : p x = 0
  · rw [hi _ hx]
    simp
  by_cases hy : p y = 0
  · rw [hi _ hy]
    simp
  let t := p y / p x
  have tx : 0 < p x := lt_of_le_of_ne (apply_nonneg p x) (Ne.symm hx)
  have ty : 0 < p y := lt_of_le_of_ne (apply_nonneg p y) (Ne.symm hy)
  have ht := div_pos ty tx
  have e : t * p x = p y := div_mul_cancel₀ _ hx
  have eq : p ((t : ℂ) • x) = p y := by
    rw [map_smul_eq_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,e]
  have hs := defect_equal hJ hc h eq
  simp only [map_smul,map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul,Complex.conj_ofReal,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hs
  apply (mul_le_mul_iff_right₀ (show 0 < t from ht)).mp
  rw [← abs_of_pos (show 0 < t from ht),← abs_mul,abs_of_pos (show 0 < t from ht),mul_add]
  exact hs.trans_eq (by rw [show t * (6 * C * p x * p y) = 6*C*(t*p x)*p y by ring,e]; ring)

end BMSZ.Howe.Moderate

import CombUnipotent.Theory.GoodIntegralOscillatorCircleBlock

/-! # The real symplectic rotation and the complementary isotropic line -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


open ClassicalSpace
open Analysis.SectionTen.Moment
open Complex (I)
open Module SiegelSeed SiegelCircle

namespace SmallD

open OscillatorChoice.Rallis.Circle (turn unit re_turn im_turn phase)

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} (D : Frame C) (hd : C.d = -1)
  {z : ℂ} {g : C.realGroup}

include hd in
theorem scalar_minus (he : C.ε = -1) (hg : Scalar C g z) (x : V) :
    g.val (x + I • C.L x) = conj z • (x + I • C.L x) := by
  have h := SiegelCircle.conjugate hg ⟨_,Circle.positive hd (C.J x)⟩
  have e : C.J (C.J x - I • C.L (C.J x)) = x + I • C.L x := by
    rw [map_sub,map_smulₛₗ,C.comm,C.J_sq,hd,he,neg_mul_neg,one_mul,one_smul,Complex.conj_I]
    module
  change g.val (C.J (C.J x - I • C.L (C.J x))) = conj z • C.J (C.J x - I • C.L (C.J x)) at h
  rwa [e] at h

include hd in
theorem scalar (he : C.ε = -1) (hg : Scalar C g z) (x : V) :
    g.val x = (z.re : ℂ) • x + (z.im : ℂ) • C.L x := by
  apply smul_right_injective V (show (2 : ℂ) ≠ 0 by norm_num)
  have hp : g.val (x - I • C.L x) = z • (x - I • C.L x) := hg ⟨_,Circle.positive hd x⟩
  have hc : conj z = z.re - (z.im : ℂ) * I := by
    simpa only [Complex.conj_re,Complex.conj_im,Complex.ofReal_neg,neg_mul,sub_eq_add_neg]
      using (Complex.re_add_im (conj z)).symm
  dsimp only
  rw [← map_smul,show (2:ℂ) • x = (x - I • C.L x) + (x + I • C.L x) by module,
    map_add,hp,scalar_minus hd he hg,hc]
  have hz := congrArg (fun a : ℂ ↦ a • (x - I • C.L x)) (Complex.re_add_im z).symm
  rw [show z • (x - I • C.L x) = (z.re + (z.im : ℂ) * I) • (x - I • C.L x) from hz]
  rw [smul_sub,smul_add,smul_smul,smul_smul,add_mul,mul_assoc,Complex.I_mul_I,
    sub_mul,mul_assoc,Complex.I_mul_I]
  module


include hd in
theorem inverse (he : C.ε = -1) (hg : Scalar C g z) (hz : conj z * z = 1) (x : V) :
    (g⁻¹).val x = (z.re : ℂ) • x - (z.im : ℂ) • C.L x := by
  simpa only [Complex.conj_re,Complex.conj_im,Complex.ofReal_neg,neg_smul,sub_eq_add_neg]
    using scalar hd he (Circle.scalar_inv hg hz) x

include hd in
theorem block (he : C.ε = -1) (hg : Scalar C g z) (hz : conj z * z = 1)
    (t : ℝ) {b : C.realGroup} (hb : Scalar C b (turn z t)) {x : V} (hx : x ∈ D.X) :
    (g * D.dilate t * b⁻¹).val x = (‖phase z t‖ : ℂ)⁻¹ • x := by
  change g.val (D.scale t ((b⁻¹).val x)) = _
  have eq : D.scale t ((b⁻¹).val x) = (‖phase z t‖ : ℂ)⁻¹ • (g⁻¹).val x := by
    rw [inverse hd he hb (unit hz t),inverse hd he hg hz,map_sub,map_smul,map_smul,
      D.scale_X _ hx,D.scale_Y _ (D.LX hx),smul_sub,smul_smul,smul_smul,smul_smul,smul_smul,
      re_turn,im_turn,Complex.ofReal_div,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_mul,
      Real.exp_neg,Complex.ofReal_inv]
    have hp := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero t)
    congr 2 <;> field_simp
  rw [eq,map_smul]
  exact congrArg (_ • ·) (g.val.apply_symm_apply x)

end SmallD
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral

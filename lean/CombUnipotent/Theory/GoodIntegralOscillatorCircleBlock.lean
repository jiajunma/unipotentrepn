import CombUnipotent.Theory.GoodIntegralOscillatorCircleRotation
import CombUnipotent.Theory.GoodIntegralOscillatorCirclePhase

/-! # The real parabolic factor along the split torus -/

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

namespace Circle

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} (D : Frame C) (hd : C.d = -1)
  {z : ℂ} {g : C.realGroup}

open Real (exp)

theorem scalar_inv (hg : Scalar C g z) (hz : conj z * z = 1) :
    Scalar C g⁻¹ (conj z) := by
  intro x
  apply g.val.injective
  rw [map_smul,hg,smul_smul,hz,one_smul]
  exact g.val.apply_symm_apply _

include hd in
theorem inverse (he : C.ε = 1) (hg : Scalar C g z) (hz : conj z * z = 1) (x : V) :
    (g⁻¹).val x = (z.re : ℂ) • x - (z.im : ℂ) • C.L x := by
  simpa only [Complex.conj_re,Complex.conj_im,Complex.ofReal_neg,neg_smul,sub_eq_add_neg]
    using scalar hd he (scalar_inv hg hz) x

include hd in
theorem block (he : C.ε = 1) (hg : Scalar C g z) (hz : conj z * z = 1)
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

end Circle
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral

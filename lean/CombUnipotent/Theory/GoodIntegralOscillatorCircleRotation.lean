import CombUnipotent.Theory.GoodIntegralOscillatorCWPrincipal

/-! # The grading rotation on the whole space in quaternionic rank one -/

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

include hd in
theorem positive (x : V) : x - I • C.L x ∈ Fock.P C := by
  rw [Fock.positive_grade hd,End.mem_eigenspace_iff,map_sub,map_smul,C.L_sq,hd,
    smul_sub,smul_smul,smul_smul,Complex.I_mul_I,mul_neg_one,neg_smul,neg_one_smul,
    sub_neg_eq_add,sub_neg_eq_add]
  exact add_comm _ _

include hd in
theorem scalar_minus (he : C.ε = 1) (hg : Scalar C g z) (x : V) :
    g.val (x + I • C.L x) = conj z • (x + I • C.L x) := by
  have h := SiegelCircle.conjugate hg ⟨_,positive hd (C.J x)⟩
  have e : C.J (C.J x - I • C.L (C.J x)) = -(x + I • C.L x) := by
    rw [map_sub,map_smulₛₗ,C.comm,C.J_sq,hd,he,one_mul,neg_one_smul,Complex.conj_I,map_neg]
    module
  change g.val (C.J (C.J x - I • C.L (C.J x))) = conj z • C.J (C.J x - I • C.L (C.J x)) at h
  rwa [e,map_neg,smul_neg,neg_inj] at h

include hd in
theorem scalar (he : C.ε = 1) (hg : Scalar C g z) (x : V) :
    g.val x = (z.re : ℂ) • x + (z.im : ℂ) • C.L x := by
  apply smul_right_injective V (show (2 : ℂ) ≠ 0 by norm_num)
  have hp : g.val (x - I • C.L x) = z • (x - I • C.L x) := hg ⟨_,positive hd x⟩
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

end Circle
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral

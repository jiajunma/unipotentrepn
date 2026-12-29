import CombUnipotent.Howe.JointCCR

/-!
# Change the contracted tensor to the paired basis

The first slot expands into creators and annihilators. The mates
in the second slot acquire opposite factors of twice i, leaving
one half in the quadratic action.
-/

noncomputable section
namespace BMSZ.Howe.JointTest
open Module MvPolynomial Finset
open scoped Classical ComplexConjugate

open BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.Fischer
open Analysis.SectionTen.Moment Fock
open Complex (I)
variable {ι E : Type} [Fintype ι] [AddCommGroup E] [Module ℂ E]
  {H : ClassicalSpace E}
variable (b : Darboux H ι)

variable [FiniteDimensional ℂ E]
open Quantization

theorem up_mates (i : ι) :
    ∑ j, up b i (base E j) • mate H j = (2*I) • b.f i := by
  simp only [up,LinearMap.smul_apply,smul_eq_mul,mul_smul,← smul_sum,expand]

theorem down_mates (i : ι) :
    ∑ j, down b i (base E j) • mate H j = (-2*I) • b.e i := by
  simp only [down,LinearMap.smul_apply,smul_eq_mul,mul_smul,← smul_sum,expand]

include b in
theorem change_mates {M : Type} [AddCommGroup M] [Module ℂ M]
    (P : E →ₗ[ℂ] E →ₗ[ℂ] M) :
    ∑ j, P (base E j) (mate H j) =
      (2*I) • ∑ i, (P (b.e i) (b.f i) - P (b.f i) (b.e i)) := by
  conv_lhs =>
    arg 2
    ext j
    rw [← expand_skew b (base E j)]
  simp only [map_add,LinearMap.add_apply,map_sum,LinearMap.sum_apply,
    map_smul,LinearMap.smul_apply,sum_add_distrib]
  conv_lhs =>
    lhs; rw [sum_comm]
  conv_lhs =>
    rhs; rw [sum_comm]
  rw [smul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [show ∑ j, up b i (base E j) • P (b.e i) (mate H j) =
      P (b.e i) (∑ j, up b i (base E j) • mate H j) from by simp,
    show ∑ j, down b i (base E j) • P (b.f i) (mate H j) =
      P (b.f i) (∑ j, down b i (base E j) • mate H j) from by simp,
    up_mates,down_mates,map_smul,map_smul,neg_mul,neg_smul,smul_sub,sub_eq_add_neg]

theorem quad_formula (Y : Module.End ℂ E) (p : Poly ι) :
    quantize H (letters b) Y p =
      (2:ℂ)⁻¹ • ∑ i, (letters b (Y (b.e i)) (pderiv i p) -
        letters b (Y (b.f i)) (X i * p)) := by
  rw [quantize,change_mates b,smul_smul,show (4*I)⁻¹*(2*I) = (2:ℂ)⁻¹ by field_simp; ring]
  simp only [LinearMap.smul_apply,LinearMap.sum_apply,block_apply,LinearMap.sub_apply,
    mul_apply_eq_comp,letters_e,letters_f]

end BMSZ.Howe.JointTest

import CombUnipotent.Theory.GoodIntegralOscillatorLadderTangent

/-! # Functional calculus for an actual positive classical element -/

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


namespace Ladder
open Real Finset Module
open Complex (I)
open Moment.Fock
open scoped SchwartzMap
variable {n : ℕ}

open ClassicalSpace
namespace Radial

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {g : C.realGroup} {q : ℕ} (D : PositiveDiagonal g q)

def value (s : ℝ) : Module.End ℂ V :=
  D.b.constr ℂ (fun i ↦ (weight s (D.d i) : ℂ) • D.b i)

theorem on_basis (s : ℝ) (i) :
    value D s (D.b i) = (weight s (D.d i) : ℂ) • D.b i := by
  simp [value]

theorem at_zero : value D 0 = 1 := by
  apply D.b.ext
  intro i
  rw [on_basis,weight_zero,Complex.ofReal_one,one_smul]
  rfl

theorem product (s r : ℝ) : value D (s+r) = value D s * value D r := by
  apply D.b.ext
  intro i
  rw [mul_apply_eq_comp,on_basis,on_basis,map_smul,on_basis,smul_smul,
    weight_add,Complex.ofReal_mul,mul_comm]

theorem scalar (s : ℝ) {a : ℝ} {x : V} (hx : g.val x = (a:ℂ) • x) :
    value D s x = (weight s a : ℂ) • x := by
  conv_lhs => rw [← D.b.sum_repr x]
  conv_rhs => rw [← D.b.sum_repr x]
  rw [map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul,on_basis,smul_comm]
  by_cases he : D.d i = a
  · rw [he]
  have hz : D.b.repr x i = 0 := D.coord_eigen hx i he
  rw [hz,zero_smul,smul_zero,smul_zero]

theorem conjugation (s : ℝ) (x : V) : C.J (value D s x) = value D s (C.J x) := by
  suffices C.J.comp (value D s) = (value D s).comp C.J from DFunLike.congr_fun this x
  apply D.b.ext
  intro i
  rw [LinearMap.comp_apply,LinearMap.comp_apply,on_basis,map_smulₛₗ,Complex.conj_ofReal,
    scalar D s (a := D.d i)]
  rw [← g.property.2,D.eigen,map_smulₛₗ,Complex.conj_ofReal]

end Radial

end Ladder
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral

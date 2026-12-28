import CombUnipotent.Theory.GoodIntegralOscillatorLadderRadial

/-! # The real radial subgroup preserves the defining form and real structure -/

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

theorem preserves (s : ℝ) (x y : V) : C.B (value D s x) (value D s y) = C.B x y := by
  suffices C.B.compl₁₂ (value D s) (value D s) = C.B from
    DFunLike.congr_fun (DFunLike.congr_fun this x) y
  apply D.b.ext
  intro i
  apply D.b.ext
  intro j
  change C.B (value D s (D.b i)) (value D s (D.b j)) = C.B (D.b i) (D.b j)
  rw [on_basis,on_basis]
  have he := g.property.1 (D.b i) (D.b j)
  rw [D.eigen,D.eigen] at he
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,← mul_assoc] at he ⊢
  by_cases h : C.B (D.b i) (D.b j) = 0
  · rw [h,mul_zero]
  have hr : D.d j * D.d i = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul,Complex.ofReal_one]
    exact mul_right_cancel₀ h (he.trans (one_mul _).symm)
  rw [← Complex.ofReal_mul,weight_pair (D.pos i) hr,Complex.ofReal_one,one_mul]

def element (s : ℝ) : C.realGroup :=
  ⟨{ value D s with
      invFun := value D (-s)
      left_inv := fun x ↦ by
        change value D (-s) (value D s x) = x
        rw [← mul_apply_eq_comp,← product,neg_add_cancel,at_zero]
        rfl
      right_inv := fun x ↦ by
        change value D s (value D (-s) x) = x
        rw [← mul_apply_eq_comp,← product,add_neg_cancel,at_zero]
        rfl },
    preserves D s,conjugation D s⟩

theorem element_zero : element D 0 = 1 := by
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  exact at_zero D

theorem element_add (s r : ℝ) : element D (s+r) = element D s * element D r := by
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  exact product D s r

theorem entries (x : V) (f : V →ₗ[ℂ] ℂ) :
    Continuous fun s ↦ f ((element D s).val x) := by
  change Continuous fun s ↦ f (value D s x)
  rw [← D.b.sum_repr x]
  simp only [map_sum,map_smul,on_basis,smul_eq_mul,weight]
  fun_prop

end Radial

end Ladder
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral

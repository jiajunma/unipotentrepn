import CombUnipotent.Theory.SiegelGeneratorProduct

/-! # The normalized commutator and its first-order term -/

noncomputable section

namespace BMSZ.Theory.SiegelGenerator
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : Bool}

variable {E : Type} [AddCommGroup E] [Module ℂ E] {F : Form ι b}

namespace Calculus
variable (A : Calculus F E) {q : ℕ}

theorem commutator (h : Fintype.card ι = if b then 2*q else 2*q+1)
    (B : Matrix ι ι ℂ) :
    A.casimir * A.M B - A.M B * A.casimir - (SiegelCasimir.offset b:ℂ) • A.M B =
      (2*q:ℂ) • A.M B - A.gradient B := by
  rw [casimir,smul_mul_assoc,mul_smul_comm,A.sum_rule,F.normalized h,Matrix.mul_smul,
    mul_one,map_smul]
  module

theorem evaluated (B Z : Matrix ι ι ℂ) (v : E) (f : E →ₗ[ℂ] ℂ)
    (hf : ∀ T w, f (A.M T w) = (F.sharp Z * T).trace * f w) :
    f (A.gradient B v) = 2 * f (A.D (F.sharp Z * B - F.sharp B * Z) v) := by
  let l : Matrix ι ι ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun X ↦ f (A.D X v)
      map_add' := by intro X Y; rw [map_add,LinearMap.add_apply,map_add]
      map_smul' := by
        intro c X
        rw [map_smul,LinearMap.smul_apply,map_smul,RingHom.id_apply] }
  have he := F.across (F.sharp Z * B) l
  rw [F.reverse,F.square] at he
  simp only [gradient,LinearMap.sum_apply,map_sum,mul_apply_eq_comp,hf,← mul_assoc]
  exact he

end Calculus

end BMSZ.Theory.SiegelGenerator

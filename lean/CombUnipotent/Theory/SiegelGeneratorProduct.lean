import CombUnipotent.Theory.SiegelGeneratorScalar
import CombUnipotent.Theory.SiegelGeneratorContract

/-! # The product formula for the compact differential operators -/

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

/-- Compact differentiation and multiplication by a matrix entry.
Only the compact generators are tested in the product rule. -/
structure Calculus (F : Form ι b) (E : Type) [AddCommGroup E] [Module ℂ E] where
  D : Matrix ι ι ℂ →ₗ[ℂ] Module.End ℂ E
  M : Matrix ι ι ℂ →ₗ[ℂ] Module.End ℂ E
  product : ∀ i j B, D (F.root i j) * M B =
    M B * D (F.root i j) - M (B * F.root i j)

namespace Calculus
variable (A : Calculus F E)

/-- Twice the compact Casimir, before the common factor one half. -/
def total : Module.End ℂ E := ∑ i, ∑ j, A.D (F.root i j) * A.D (F.root j i)

def casimir : Module.End ℂ E := (2:ℂ)⁻¹ • A.total

def gradient (B : Matrix ι ι ℂ) : Module.End ℂ E :=
  ∑ i, ∑ j, A.M (B * F.root i j) * A.D (F.root j i)

theorem twice (i j : ι) (B : Matrix ι ι ℂ) :
    A.D (F.root i j) * A.D (F.root j i) * A.M B =
      A.M B * (A.D (F.root i j) * A.D (F.root j i)) -
        A.M (B * F.root i j) * A.D (F.root j i) -
        A.M (B * F.root j i) * A.D (F.root i j) +
        A.M (B * (F.root j i * F.root i j)) := by
  rw [mul_assoc,A.product,mul_sub,← mul_assoc,A.product,A.product,sub_mul,mul_assoc,
    mul_assoc,sub_sub_eq_add_sub]
  abel

theorem sum_rule (B : Matrix ι ι ℂ) :
    A.total * A.M B = A.M B * A.total - A.gradient B - A.gradient B +
      A.M (B * ∑ i, ∑ j, F.root j i * F.root i j) := by
  have h : (∑ i, ∑ j, A.M (B * F.root j i) * A.D (F.root i j)) = A.gradient B :=
    Finset.sum_comm
  simp only [total,Finset.sum_mul,A.twice,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    h,Finset.mul_sum,map_sum,gradient]

end Calculus

end BMSZ.Theory.SiegelGenerator

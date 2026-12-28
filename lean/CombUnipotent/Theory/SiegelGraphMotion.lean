import CombUnipotent.Theory.SiegelGraphDerivative
import CombUnipotent.Theory.SiegelGraphDensity

/-! # The tangent of a quotient of two moving blocks -/

noncomputable section

namespace BMSZ.Theory.SiegelGraph
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap
open SiegelGenerator

open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : Bool}

variable {M N : ℝ → Matrix ι ι ℂ} {X Y : Matrix ι ι ℂ}

theorem quotient {Q : Form ι b} {Z B : Matrix ι ι ℂ} (hz : Q.sharp Z * Z = 1)
    (hm : M 0 = Z) (hn : N 0 = 1) (h₁ : Tangent M (-B))
    (h₂ : Tangent N (-(Q.sharp B * Z))) :
    Tangent (fun t ↦ M t * (N t)⁻¹) (Z * (Q.sharp B * Z - Q.sharp Z * B)) := by
  have hx := h₁.mul (h₂.inverse hn)
  rw [hm,hn,inv_one,mul_one,neg_neg,neg_add_eq_sub] at hx
  rw [mul_sub,← mul_assoc Z (Q.sharp Z),mul_eq_one_comm.mp hz,one_mul]
  exact hx

end BMSZ.Theory.SiegelGraph

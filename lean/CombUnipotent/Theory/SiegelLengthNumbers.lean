import CombUnipotent.Theory.SiegelLengthFactors
import CombUnipotent.Theory.SiegelCharacterFactors

/-! # The two complementary length bounds on the unitary axis -/

noncomputable section

namespace BMSZ.Theory.SiegelLength
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

variable {H : Type} [Group H]

/-- The single-series bound, with the two linear symplectic
characters distinguished by triviality. -/
def width (s : Kind) (k : ℕ) (ψ : H →* ℂ) : ℕ :=
  match s with
  | .B => k / 2 + 1
  | .D => k / 2 + if (k / 2 + if ψ = 1 then 0 else 1) % 2 = 0 then 1 else 0
  | .C | .M => 2
  | .Dstar => 1
  | .Cstar => k + 1

/-- Lee--Zhu's two reductive diagrams at the unitary axis. Here
$n$ is the symplectic rank and $\alpha$ the class modulo four. -/
def leeZhu (n α : ℕ) : ℕ :=
  if ((n + α + 1) / 2) % 2 = 1 then n / 2 + 1 else (n + 1) / 2 + 1

theorem odd (ψ : H →* ℂ) {k : ℕ} (h : k % 2 = 1) (α : ℕ) :
    width .B k ψ = leeZhu (k-1) α := by
  rw [width,leeZhu]
  split <;> omega

theorem even (ψ : H →* ℂ) {k : ℕ} (h : k % 2 = 0) (hn : 2 ≤ k) :
    width .D k ψ = leeZhu (k-1) (if ψ = 1 then 0 else 2) := by
  by_cases he : ψ = 1 <;> simp only [width,leeZhu,he,↓reduceIte] <;>
    split <;> split <;> omega

theorem odd_sum (χ ψ : H →* ℂ) {k : ℕ} (h : k % 2 = 1) :
    width .B k χ + width .B k ψ = k+1 := by
  simp only [width]
  omega

theorem even_sum (χ ψ : H →* ℂ) {k : ℕ} (h : k % 2 = 0) (hχ : χ = 1) (hψ : ψ ≠ 1) :
    width .D k χ + width .D k ψ = k+1 := by
  simp only [width,hχ,hψ,↓reduceIte]
  split <;> split <;> omega

end BMSZ.Theory.SiegelLength

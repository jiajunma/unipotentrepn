import CombUnipotent.Theory.SiegelBoundaryReality

/-! # The determinant twist is trivial on the actual parabolic -/

noncomputable section

namespace BMSZ.Theory.SiegelBoundary
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelSeed
variable (P : SiegelProblem) (i : Cases P.s P.xs)
  (D : Frame P.R.space)

theorem twist_square (g : P.R.G) : (P.family.χ i).val g ^ 2 = 1 := by
  rw [P.twist]
  split
  · rw [sq]
    exact Fock.full_square (rep P.R g)
  simp

theorem twist_one {g : P.R.G} (hg : Keeps D.X (rep P.R g)) :
    (P.family.χ i).val g = 1 := by
  obtain ⟨k,hk,hx,he⟩ := reduce (P.family.phase i).large D (P.family.χ i).val (by
    intro c hc _
    exact SiegelSeed.constant ((P.family.χ i).cont.comp hc) (fun x ↦ by
      rw [show 4 = 2*2 from rfl,pow_mul,Function.comp_apply,twist_square,one_pow])) hg
  rw [he,P.twist]
  split
  · exact full_one D hx hk
  rfl

end BMSZ.Theory.SiegelBoundary

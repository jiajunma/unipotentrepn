import CombUnipotent.Theory.JAMSNeutralEvaluation
import CombUnipotent.Theory.JAMSDiagonalCartan

/-! # The full neutral diagonal in the paired Cartan -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open Module Finset

/-- The full doubled spectrum in the anti-diagonal convention. -/
def axisEntry (n : ℕ) (l : List ℤ) (i : Fin n) : ℤ :=
  (if i.val < n / 2 then l.getD i.val 0 else 0) -
    (if i.rev.val < n / 2 then l.getD i.rev.val 0 else 0)

/-- The full neutral diagonal, before the scaling by one half in (2.1). -/
def neutralAxis (f : Family) (n : ℕ) (l : List ℤ) : matrixDiagonal f n :=
  let d : Fin n → ℂ := fun i ↦ (axisEntry n l i : ℂ)
  have hd : ∀ i, d i.rev = -d i := by
    intro i
    simp only [d, axisEntry, Fin.rev_rev, Int.cast_sub, neg_sub]
  ⟨⟨Matrix.diagonal d, diagonal_skew_of_rev hd⟩, Matrix.isDiag_diagonal d⟩

end BMSZ.Theory.Paper.JAMS.Family

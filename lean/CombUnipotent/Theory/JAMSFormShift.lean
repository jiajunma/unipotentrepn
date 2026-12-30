import CombUnipotent.Theory.JAMSOppositeGenerators
import CombUnipotent.Theory.JAMSFormInvariant
import CombUnipotent.Theory.JAMSNeutralEvaluation
import CombUnipotent.Theory.JAMSQuadraticScalar

/-! # The shifted diagonal and the classical quadratic scalar -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family

/-- The prescribed highest weight extended by zero outside the first half. -/
def formLeading (f : Family) (n : ℕ) (l : List ℤ) : Fin n → ℂ :=
  leadingPart fun i ↦ ((l.getD i.val 0 - f.twiceRho n i.val : ℤ) : ℂ) / 2

/-- Eigenvalue of the projected diagonal unit on the highest line. -/
def projectedShift (f : Family) (n : ℕ) (l : List ℤ) (i : Fin n) : ℂ :=
  formLeading f n l i - formLeading f n l i.rev

/-- Each pair of opposite directions contributes the diagonal bracket once. -/
def formEigenvalue (f : Family) {n : ℕ} (μ : Fin n → ℂ) : ℂ :=
  (∑ i, μ i ^ 2) + ∑ i, ∑ j, if i < j then oppositeFactor f i j * (μ i - μ j) else 0

/-- The list and the shift both use the doubled coordinates of (2.1). -/
def formScalar (f : Family) (n : ℕ) (l : List ℤ) : ℂ :=
  (((∑ i : Fin (n / 2), (l.getD i.val 0) ^ 2 : ℤ) : ℂ) -
    ((∑ i : Fin (n / 2), (f.twiceRho n i.val) ^ 2 : ℤ) : ℂ)) / 2

end BMSZ.Theory.Paper.JAMS.Family

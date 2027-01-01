import CombUnipotent.LeviExtension.InducedGradeModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The real upper matrices with unit diagonal satisfying the form equation. -/
def radicalUpper (l : κ → ℤ) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ)
    (y : Matrix κ κ ℂ) : Prop :=
  (∃ x h, radicalGrade l 1 x ∧ radicalGrade l 2 h ∧ y = 1 + (x + h)) ∧
    C y = y ∧ s y * y = 1

/-- The polynomial chart with values in the defining matrix space. -/
def radicalChart (X Z : Submodule ℝ (Matrix κ κ ℂ)) (a : X × Z) : Matrix κ κ ℂ :=
  radicalMatrix a.1.val a.2.val

end BMSZ.Theory.LeviExtension

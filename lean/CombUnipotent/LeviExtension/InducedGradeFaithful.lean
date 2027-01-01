import CombUnipotent.LeviExtension.InducedGradeInject
import CombUnipotent.LeviExtension.InducedGradeModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The chart on the real coordinate pair is injective. -/
theorem radical_layer_injective
    (l : κ → ℤ) (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1)
    (X Z : Submodule ℝ (Matrix κ κ ℂ))
    (hx : ∀ x : X, radicalGrade l 1 x.val)
    (hz : ∀ u : Z, radicalGrade l 2 u.val) :
    Function.Injective (fun a : X × Z => radicalMatrix a.1.val a.2.val) := by
  rintro ⟨x, u⟩ ⟨y, v⟩ h
  obtain ⟨hxy, huv⟩ := radical_matrix_injective l hl x.val u.val y.val v.val
    (hx x) (hz u) (hx y) (hz v) h
  exact Prod.ext (Subtype.ext hxy) (Subtype.ext huv)

end BMSZ.Theory.LeviExtension

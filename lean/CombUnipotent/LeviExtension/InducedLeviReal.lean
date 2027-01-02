import CombUnipotent.LeviExtension.InducedLeviModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Reality descends to the remaining factor. -/
theorem levi_factor_real (l : κ → ℤ) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hC : ∀ a b, C (a * b) = C a * C b) (d : Matrix κ κ ℂ) (hd : leviDiagonal l C s d) (y : Matrix κ κ ℂ) (hr : C (d * y) = d * y) : C y = y := by
  rw [hC, hd.2.1] at hr
  calc
    C y = s d * (d * C y) := by
      rw [← mul_assoc, hd.2.2, one_mul]
    _ = s d * (d * y) := congrArg (fun z => s d * z) hr
    _ = y := by
      rw [← mul_assoc, hd.2.2, one_mul]

end BMSZ.Theory.LeviExtension

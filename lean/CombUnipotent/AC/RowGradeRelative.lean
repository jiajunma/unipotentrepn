import CombUnipotent.AC.RowPath
import CombUnipotent.AC.RowGradeFamily
import CombUnipotent.AC.RowSplitInvolution
import CombUnipotent.AC.RowSplitOdd

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}

/-- The graded operator is odd on the entire family. -/
theorem grade_relative (u : Finset ι) (α : ι → R) (b : ι → ℕ) (a : ℕ) (s : R)
    (hf : aeval (-root (equation u α b a s)) (equation u α b a s) = 0) :
    Function.Involutive (reflectRow (equation u α b a s) (equation u α b a s) hf) ∧
      ∀ z, reflectRow (equation u α b a s) (equation u α b a s) hf
          (root (equation u α b a s) * z) =
        -(root (equation u α b a s) *
          reflectRow (equation u α b a s) (equation u α b a s) hf z) := by
  exact ⟨row_involution hf, fun z => row_odd hf z⟩

end BMSZ.AC.TypeA.Row

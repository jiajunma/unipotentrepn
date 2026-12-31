import CombUnipotent.AC.RowPath
import CombUnipotent.AC.RowGradeStable
import CombUnipotent.AC.RowSplitReflection

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}

/-- The two noncentral sides together support the reflection. -/
theorem grade_even (u : Finset ι) (α : ι → R) (b : ι → ℕ) (s : R) : aeval (-root (wings u α b s)) (wings u α b s) = 0 := by exact grade_stable 1 (by rw [one_mul, row_reflection])

end BMSZ.AC.TypeA.Row

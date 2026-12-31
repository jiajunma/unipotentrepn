import CombUnipotent.AC.RowPath
import CombUnipotent.AC.RowGradeStable
import CombUnipotent.AC.RowGradeParity

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}

/-- The whole row admits the reflection. -/
theorem grade_family (u : Finset ι) (α : ι → R) (b : ι → ℕ) (a : ℕ) (s : R) :
    aeval (-root (equation u α b a s)) (equation u α b a s) = 0 := by
  exact grade_stable _ (grade_parity u α b a s)

end BMSZ.AC.TypeA.Row

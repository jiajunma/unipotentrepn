import CombUnipotent.AC.RowPath
import CombUnipotent.AC.RowGradeStable

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}

/-- The residual power admits the reflection. -/
theorem grade_power (R : Type) [CommRing R] (a : ℕ) : aeval (-root (X ^ a : R[X])) (X ^ a : R[X]) = 0 := by
  apply grade_stable ((-1 : R[X]) ^ a)
  rw [X_pow_comp, ← mul_pow, neg_one_mul]

end BMSZ.AC.TypeA.Row

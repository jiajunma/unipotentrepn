import CombUnipotent.AC.RowPath
import CombUnipotent.AC.RowSplitReflection

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}

/-- The relative equation has parity given by the residual length. -/
theorem grade_parity (u : Finset ι) (α : ι → R) (b : ι → ℕ) (a : ℕ) (s : R) : (equation u α b a s).comp (-X) = (-1 : R[X]) ^ a * (equation u α b a s) := by
  rw [equation, mul_comp, X_pow_comp, row_reflection]
  rw [← neg_one_mul (X : R[X]), mul_pow, mul_assoc]

end BMSZ.AC.TypeA.Row

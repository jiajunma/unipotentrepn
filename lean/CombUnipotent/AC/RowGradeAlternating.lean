import CombUnipotent.AC.RowPath
import CombUnipotent.AC.RowGradeEvenLift
import CombUnipotent.AC.RowSplitPower

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}

/-- The projected chain alternates from its original generator grade. -/
theorem grade_alternating (h : IsCoprime p q) (hp : aeval (-root p) p = 0)
    (hq : aeval (-root q) q = 0) (hf : aeval (-root (p * q)) (p * q) = 0)
    (e : AdjoinRoot (p * q)) (he : splitRow p q e = (1, 0)) (i : ℕ) :
    reflectRow (p * q) (p * q) hf (root (p * q) ^ i * e) =
      (-1 : AdjoinRoot (p * q)) ^ i * (root (p * q) ^ i * e) := by
  rw [map_mul, row_power hf i, grade_even_lift h hp hq hf e he, mul_assoc]

end BMSZ.AC.TypeA.Row

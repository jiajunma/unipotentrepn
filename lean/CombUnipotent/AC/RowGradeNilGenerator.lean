import CombUnipotent.AC.RowPath
import CombUnipotent.AC.RowGradeNil

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}

/-- At residual length zero the projected generator vanishes. -/
theorem grade_nil_generator (h : IsCoprime (X ^ 0 : R[X]) q) (e : AdjoinRoot ((X : R[X]) ^ 0 * q)) (he : splitRow (X ^ 0) q e = (1, 0)) : e = 0 := by simpa only [pow_zero, one_mul] using grade_nil h e he

end BMSZ.AC.TypeA.Row

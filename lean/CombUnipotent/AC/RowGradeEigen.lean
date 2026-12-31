import CombUnipotent.AC.RowPath
import CombUnipotent.AC.RowGradeEvenLift

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}

/-- Multiplying the grading by the initial sign retains the sign of the generator. -/
theorem grade_eigen (h : IsCoprime p q) (hp : aeval (-root p) p = 0)
    (hq : aeval (-root q) q = 0) (hf : aeval (-root (p * q)) (p * q) = 0)
    (e : AdjoinRoot (p * q)) (he : splitRow p q e = (1, 0)) (ε : R) :
    ε • reflectRow (p * q) (p * q) hf e = ε • e := by rw [grade_even_lift h hp hq hf e he]

end BMSZ.AC.TypeA.Row

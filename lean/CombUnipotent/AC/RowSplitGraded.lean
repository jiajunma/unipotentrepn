import CombUnipotent.AC.RowPath
import CombUnipotent.AC.RowSplitNatural

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}

/-- The two-factor decomposition intertwines both gradings. -/
theorem row_graded (hp : aeval (-root p) p = 0) (hq : aeval (-root q) q = 0) (hf : aeval (-root (p * q)) (p * q) = 0) (z : AdjoinRoot (p * q)) :
    splitRow p q (reflectRow (p * q) (p * q) hf z) =
      (reflectRow p p hp (splitRow p q z).1, reflectRow q q hq (splitRow p q z).2) := by
  apply Prod.ext
  · exact DFunLike.congr_fun (row_natural (dvd_mul_right p q) hf hp) z
  · exact DFunLike.congr_fun (row_natural (dvd_mul_left q p) hf hq) z

end BMSZ.AC.TypeA.Row

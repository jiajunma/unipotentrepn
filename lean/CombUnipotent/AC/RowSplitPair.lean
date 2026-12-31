import CombUnipotent.AC.RowPath
import CombUnipotent.AC.RowSplitMap

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}

/-- The two residues of a polynomial are its ordinary images. -/
theorem row_pair (p q : R[X]) (t : R[X]) :
    splitRow p q (mk (p * q) t) = (mk p t, mk q t) := by
  apply Prod.ext
  · change algHomOfDvd R (p * q) p (dvd_mul_right p q) (mk (p * q) t) = mk p t
    exact row_map (dvd_mul_right p q) t
  · change algHomOfDvd R (p * q) q (dvd_mul_left q p) (mk (p * q) t) = mk q t
    exact row_map (dvd_mul_left q p) t

end BMSZ.AC.TypeA.Row

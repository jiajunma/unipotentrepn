import CombUnipotent.AC.RowPath

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}

/-- The two components have the prescribed roots. -/
theorem row_root (p q : R[X]) : splitRow p q (root (p * q)) = (root p, root q) := by
  unfold splitRow
  apply Prod.ext
  · change (AdjoinRoot.algHomOfDvd R (p * q) p (dvd_mul_right p q)) (root (p * q)) = root p
    exact AdjoinRoot.algHomOfDvd_root (R := R) (p * q) p (dvd_mul_right p q)
  · change (AdjoinRoot.algHomOfDvd R (p * q) q (dvd_mul_left q p)) (root (p * q)) = root q
    exact AdjoinRoot.algHomOfDvd_root (R := R) (p * q) q (dvd_mul_left q p)

end BMSZ.AC.TypeA.Row

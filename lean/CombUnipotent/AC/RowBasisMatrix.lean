import Mathlib.Algebra.Polynomial.BigOperators
import CombUnipotent.AC.RowPath
import CombUnipotent.AC.RowBasisCoordinates

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}
variable {S : Type} [CommRing S]

/-- All entries of the relative row operator specialize by the same polynomial formula. -/
theorem basis_matrix (φ : R →+* S) (u : Finset ι) (α : ι → R) (b : ι → ℕ) (a : ℕ) (s : R) (i j : ℕ) :
    φ (((X ^ (j + 1) : R[X]) %ₘ (equation u α b a s)).coeff i) = ((X ^ (j + 1) : S[X]) %ₘ (equation u (φ ∘ α) b a (φ s))).coeff i := by
  simpa [Polynomial.map_pow, Polynomial.map_X] using
    (basis_coordinates φ u α b a s (X ^ (j + 1)) i)

end BMSZ.AC.TypeA.Row

import Mathlib.Algebra.Polynomial.BigOperators
import CombUnipotent.AC.RowPath
import CombUnipotent.AC.RowBasisRemainder

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}
variable {S : Type} [CommRing S]

/-- Every polynomial coefficient of the remainder specializes separately. -/
theorem basis_coordinates (φ : R →+* S) (u : Finset ι) (α : ι → R) (b : ι → ℕ) (a : ℕ) (s : R) (t : R[X]) (i : ℕ) :
    φ ((t %ₘ (equation u α b a s)).coeff i) =
      (t.map φ %ₘ (equation u (φ ∘ α) b a (φ s))).coeff i := by
  simpa only [Polynomial.coeff_map] using
    congrArg (fun p : S[X] => p.coeff i) (basis_remainder φ u α b a s t)

end BMSZ.AC.TypeA.Row

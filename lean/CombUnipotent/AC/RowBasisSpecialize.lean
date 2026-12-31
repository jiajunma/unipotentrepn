import Mathlib.Algebra.Polynomial.BigOperators
import CombUnipotent.AC.RowPath
import CombUnipotent.AC.RowBasisMapWings

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}
variable {S : Type} [CommRing S]

/-- The entire family specializes to the equation at the new parameter. -/
theorem basis_specialize (φ : R →+* S) (u : Finset ι) (α : ι → R) (b : ι → ℕ) (a : ℕ) (s : R) :
    (equation u α b a s).map φ = (equation u (φ ∘ α) b a (φ s)) := by
  simp only [equation, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    basis_map_wings]

end BMSZ.AC.TypeA.Row

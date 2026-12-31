import Mathlib.Algebra.Polynomial.BigOperators
import CombUnipotent.AC.RowPath
import CombUnipotent.AC.RowBasisMonic
import CombUnipotent.AC.RowBasisSpecialize

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}
variable {S : Type} [CommRing S]

/-- Remainders of arbitrary vectors commute with specialization. -/
theorem basis_remainder (φ : R →+* S) (u : Finset ι) (α : ι → R) (b : ι → ℕ) (a : ℕ) (s : R) (t : R[X]) : (t %ₘ (equation u α b a s)).map φ = t.map φ %ₘ (equation u (φ ∘ α) b a (φ s)) := by
  rw [Polynomial.map_modByMonic φ (basis_monic u α b a s), basis_specialize]

end BMSZ.AC.TypeA.Row

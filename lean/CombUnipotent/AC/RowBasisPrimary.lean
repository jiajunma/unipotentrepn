import Mathlib.Algebra.Polynomial.BigOperators
import CombUnipotent.AC.RowPath

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}
variable {S : Type} [CommRing S]

/-- The primary equation is monic. -/
theorem basis_primary (c : R) (n : ℕ) : (primary c n).Monic := by
  unfold primary
  exact (monic_X_sub_C c).pow n

end BMSZ.AC.TypeA.Row

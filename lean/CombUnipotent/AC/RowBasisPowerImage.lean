import Mathlib.Algebra.Polynomial.BigOperators
import CombUnipotent.AC.RowPath

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}
variable {S : Type} [CommRing S]

/-- The algebra map carries every power to the corresponding power. -/
theorem basis_power_image (φ : R →+* S) (q : S[X]) (h : q ∣ p.map φ) (i : ℕ) :
    AdjoinRoot.map φ p q h (root p ^ i) = root q ^ i := by
  rw [_root_.map_pow, AdjoinRoot.map_root φ p q h]

end BMSZ.AC.TypeA.Row

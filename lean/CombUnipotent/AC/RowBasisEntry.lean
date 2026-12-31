import Mathlib.Algebra.Polynomial.BigOperators
import CombUnipotent.AC.RowPath
import CombUnipotent.AC.RowBasisPowers
import CombUnipotent.AC.RowBasisRead

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}
variable {S : Type} [CommRing S]

/-- A companion matrix entry is the coefficient of an explicit polynomial remainder. -/
theorem basis_entry (hp : p.Monic) (i j : Fin p.natDegree) :
    (AdjoinRoot.powerBasis' hp).basis.repr (root p * (AdjoinRoot.powerBasis' hp).basis j) i = ((X ^ (j.val + 1) : R[X]) %ₘ p).coeff i.val := by
  rw [basis_powers hp j]
  have h : root p * root p ^ j.val = mk p (X ^ (j.val + 1)) := by
    rw [_root_.map_pow, AdjoinRoot.mk_X, pow_succ']
  rw [h, basis_read hp]

end BMSZ.AC.TypeA.Row

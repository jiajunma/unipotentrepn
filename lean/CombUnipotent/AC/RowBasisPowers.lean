import Mathlib.Algebra.Polynomial.BigOperators
import CombUnipotent.AC.RowPath

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}
variable {S : Type} [CommRing S]

/-- The canonical basis is the list of powers of the row operator. -/
theorem basis_powers (hp : p.Monic) (i : Fin p.natDegree) : (AdjoinRoot.powerBasis' hp).basis i = root p ^ i.val := by exact (AdjoinRoot.powerBasis' hp).basis_eq_pow i

end BMSZ.AC.TypeA.Row

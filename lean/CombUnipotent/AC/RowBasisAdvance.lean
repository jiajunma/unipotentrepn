import Mathlib.Algebra.Polynomial.BigOperators
import CombUnipotent.AC.RowPath
import CombUnipotent.AC.RowBasisPowers

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}
variable {S : Type} [CommRing S]

/-- Multiplication by the generator advances all powers below the final slot. -/
theorem basis_advance (hp : p.Monic) (i j : Fin p.natDegree) (h : j.val = i.val + 1) :
    root p * (AdjoinRoot.powerBasis' hp).basis i = (AdjoinRoot.powerBasis' hp).basis j := by
  rw [basis_powers hp i, basis_powers hp j, h, pow_succ']

end BMSZ.AC.TypeA.Row

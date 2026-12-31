import Mathlib.Algebra.Polynomial.BigOperators
import CombUnipotent.AC.RowPath
import CombUnipotent.AC.RowBasisPowers
import CombUnipotent.AC.RowSplitPower

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}
variable {S : Type} [CommRing S]

/-- The power basis reads the alternating grading starting at the generator. -/
theorem basis_graded (hp : p.Monic) (h : aeval (-root p) p = 0) (i : Fin p.natDegree) :
    reflectRow p p h ((AdjoinRoot.powerBasis' hp).basis i) =
      (-1 : AdjoinRoot p) ^ i.val * (AdjoinRoot.powerBasis' hp).basis i := by
  simp only [basis_powers hp i]
  exact row_power h i.val

end BMSZ.AC.TypeA.Row

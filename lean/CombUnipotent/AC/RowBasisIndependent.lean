import Mathlib.Algebra.Polynomial.BigOperators
import CombUnipotent.AC.RowPath
import CombUnipotent.AC.RowBasisPowers

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}
variable {S : Type} [CommRing S]

/-- The row powers are independent over the coefficient ring. -/
theorem basis_independent (hp : p.Monic) : LinearIndependent R (fun i : Fin p.natDegree => root p ^ i.val) := by
  have hf : (fun i : Fin p.natDegree => root p ^ i.val) =
      (fun i : Fin p.natDegree => (AdjoinRoot.powerBasis' hp).basis i) := by
    funext i
    exact (basis_powers hp i).symm
  rw [hf]
  exact (AdjoinRoot.powerBasis' hp).basis.linearIndependent

end BMSZ.AC.TypeA.Row

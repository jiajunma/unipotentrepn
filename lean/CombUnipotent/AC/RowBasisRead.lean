import Mathlib.Algebra.Polynomial.BigOperators
import CombUnipotent.AC.RowPath

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}
variable {S : Type} [CommRing S]

/-- The coefficient functional in the power basis is the canonical remainder coordinate. -/
theorem basis_read (hp : p.Monic) (t : R[X]) (i : Fin p.natDegree) :
    (AdjoinRoot.powerBasis' hp).basis.repr (mk p t) i = (t %ₘ p).coeff i.val := by
  change (modByMonicHom hp (mk p t)).coeff i.val = _
  rw [modByMonicHom_mk]

end BMSZ.AC.TypeA.Row

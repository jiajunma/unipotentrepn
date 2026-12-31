import CombUnipotent.Unitary.MatrixBijection
import CombUnipotent.Unitary.Erase
import CombUnipotent.Unitary.ReadFlag
import CombUnipotent.CountingProof.AEnumerate
import CombUnipotent.Unitary.MixedFibreColumns

noncomputable section
namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD
open Representative
open scoped Classical

variable {μ ν : YoungDiagram} {bs : DualPart} {pq a : Signs}

/-- The support condition is equivalent to the equation of the underlying parent diagram. -/
theorem mixed_membership (h : μ.colLens = glRaw ν.colLens bs) (F : SignFixed μ pq)
    (E : {e : Signed ν // addPair e.val.sig bs.sum = pq}) :
    F.val.val ∈ support E.val.val bs ↔ recover F.val.val bs = E.val.val := by
  apply fibre
  rw [E.val.property]
  exact mixed_columns h F

end BMSZ.TypeA.Induction

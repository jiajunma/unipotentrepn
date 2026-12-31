import CombUnipotent.Unitary.MatrixBijection
import CombUnipotent.Unitary.Erase
import CombUnipotent.Unitary.ReadFlag
import CombUnipotent.CountingProof.AEnumerate

noncomputable section
namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD
open Representative
open scoped Classical

variable {μ ν : YoungDiagram} {bs : DualPart} {pq a : Signs}

/-- Passing through the actual orbit retains the signed label. -/
theorem mixed_correspondence (A : Family) (Y : UnitFixed μ pq) :
    A.signedOrbits μ pq (A.correspondence μ pq Y) = unitaryFixedEquiv μ pq Y := by
  exact (A.signedOrbits μ pq).apply_symm_apply (unitaryFixedEquiv μ pq Y)

end BMSZ.TypeA.Induction

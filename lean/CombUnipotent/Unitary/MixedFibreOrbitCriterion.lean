import CombUnipotent.Unitary.MatrixBijection
import CombUnipotent.Unitary.Erase
import CombUnipotent.Unitary.ReadFlag
import CombUnipotent.CountingProof.AEnumerate
import CombUnipotent.Unitary.MixedFibreMembership

noncomputable section
namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD
open Representative
open scoped Classical

variable {μ ν : YoungDiagram} {bs : DualPart} {pq a : Signs}

/-- The orbit parameter of the mixed induction is characterized by erasure. -/
theorem mixed_orbit_criterion
    (h : μ.colLens = glRaw ν.colLens bs) (A : Family)
    (x : Orbits (A.Q pq) μ) (i : Shifted ν bs.sum pq) :
    (A.signedOrbits μ pq x).val.val ∈ support (shiftedSigns ν bs.sum pq i).val.val bs ↔
      recover (A.signedOrbits μ pq x).val.val bs =
        (shiftedSigns ν bs.sum pq i).val.val := by
  exact mixed_membership h (A.signedOrbits μ pq x) (shiftedSigns ν bs.sum pq i)

end BMSZ.TypeA.Induction

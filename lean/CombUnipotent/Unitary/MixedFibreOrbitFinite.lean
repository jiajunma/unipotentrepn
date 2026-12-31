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

/-- There are finitely many actual Hermitian nilpotent orbits at fixed shape and signature. -/
theorem mixed_orbit_finite (A : Family) : Finite (Orbits (A.Q pq) μ) := by
  exact Finite.of_injective (A.signedOrbits μ pq) (A.signedOrbits μ pq).injective

end BMSZ.TypeA.Induction

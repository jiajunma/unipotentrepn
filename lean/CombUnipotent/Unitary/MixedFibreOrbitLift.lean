import CombUnipotent.Unitary.MatrixBijection
import CombUnipotent.Unitary.Erase
import CombUnipotent.Unitary.ReadFlag
import CombUnipotent.CountingProof.AEnumerate
import CombUnipotent.Unitary.MixedFibreOrbits

noncomputable section
namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD
open Representative
open scoped Classical

variable {μ ν : YoungDiagram} {bs : DualPart} {pq a : Signs}

/-- Every shifted painting occurs over an actual orbit of the specified Hermitian form. -/
theorem mixed_orbit_lift (h : μ.colLens = glRaw ν.colLens bs) (A : Family) (i : Shifted ν bs.sum pq) : ∃ x : Orbits (A.Q pq) μ, (A.signedOrbits μ pq x).val.val ∈ support (shiftedSigns ν bs.sum pq i).val.val bs := by
  obtain ⟨π, ho, he⟩ := mixed_orbits h A pq
  obtain ⟨x, hx⟩ := ho i
  exact ⟨x, (he x i).mpr hx⟩

end BMSZ.TypeA.Induction

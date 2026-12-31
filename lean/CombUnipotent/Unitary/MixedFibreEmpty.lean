import CombUnipotent.Unitary.MatrixBijection
import CombUnipotent.Unitary.Erase
import CombUnipotent.Unitary.ReadFlag
import CombUnipotent.CountingProof.AEnumerate
import CombUnipotent.Unitary.MixedFibreOrbitLift
import CombUnipotent.Unitary.MixedFibreOrbits

noncomputable section
namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD
open Representative
open scoped Classical

variable {μ ν : YoungDiagram} {bs : DualPart} {pq a : Signs}

/-- An impossible signature on either side forces emptiness on the other side. -/
theorem mixed_empty (h : μ.colLens = glRaw ν.colLens bs) (A : Family) :
    IsEmpty (Orbits (A.Q pq) μ) ↔ IsEmpty (Shifted ν bs.sum pq) := by
  constructor
  · intro hEmpty
    refine ⟨fun i => ?_⟩
    obtain ⟨x, hx⟩ := mixed_orbit_lift h A i
    exact hEmpty.false x
  · intro hEmpty
    obtain ⟨π, hπ, hπ'⟩ := mixed_orbits h A pq
    exact ⟨fun x => hEmpty.false (π x)⟩

end BMSZ.TypeA.Induction

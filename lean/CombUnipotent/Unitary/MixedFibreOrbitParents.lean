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

/-- Each Hermitian orbit has exactly one shifted painting as parent. -/
theorem mixed_orbit_parents (h : μ.colLens = glRaw ν.colLens bs) (A : Family)
    (x : Orbits (A.Q pq) μ) :
    ∃! i : Shifted ν bs.sum pq,
      (A.signedOrbits μ pq x).val.val ∈
        support (shiftedSigns ν bs.sum pq i).val.val bs := by
  obtain ⟨π, _, he⟩ := mixed_orbits h A pq
  refine ⟨π x, (he x (π x)).mpr rfl, ?_⟩
  intro i hi
  exact ((he x i).mp hi).symm

end BMSZ.TypeA.Induction

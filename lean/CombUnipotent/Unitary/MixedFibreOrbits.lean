import CombUnipotent.Unitary.MatrixBijection
import CombUnipotent.Unitary.Erase
import CombUnipotent.Unitary.ReadFlag
import CombUnipotent.CountingProof.AEnumerate
import CombUnipotent.Unitary.MixedFibreLabels

noncomputable section
namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD
open Representative
open scoped Classical

variable {μ ν : YoungDiagram} {bs : DualPart} {pq a : Signs}

/-- The partition on the specified Hermitian form has one nonempty fibre per shifted painting. -/
theorem mixed_orbits (h : μ.colLens = glRaw ν.colLens bs) (A : Family) (pq : Signs) :
    ∃ π : Orbits (A.Q pq) μ → Shifted ν bs.sum pq, Function.Surjective π ∧ ∀ F E, (A.signedOrbits μ pq F).val.val ∈ support (shiftedSigns ν bs.sum pq E).val.val bs ↔ π F = E := by
  obtain ⟨π, ho, he⟩ := mixed_labels h (pq := pq)
  refine ⟨fun F ↦ π (A.signedOrbits μ pq F), ho.comp (A.signedOrbits μ pq).surjective, ?_⟩
  intro F E
  exact he (A.signedOrbits μ pq F) E

end BMSZ.TypeA.Induction

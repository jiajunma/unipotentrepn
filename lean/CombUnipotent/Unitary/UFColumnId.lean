import CombUnipotent.Unitary.UFColumnEval
import CombUnipotent.Unitary.UFColumnModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical ComplexConjugate InnerProductSpace

variable {K I J Z V H Y : Type} [Group K] [TopologicalSpace K]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The group identity fixes every operator. -/
theorem columnConjugation_one (r : K →* Module.End ℂ V) (τ : K →* Module.End ℂ Z)
    (A : Z →ₗ[ℂ] V) : columnConjugation r τ 1 A = A := by
  ext x
  rw [columnConjugation_apply]
  simp

end BMSZ.Theory.Paper.JAMS

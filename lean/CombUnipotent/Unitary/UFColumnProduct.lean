import CombUnipotent.Unitary.UFColumnEval
import CombUnipotent.Unitary.UFColumnModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical ComplexConjugate InnerProductSpace

variable {K I J Z V H Y : Type} [Group K] [TopologicalSpace K]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Translation of operators respects the order of the group action. -/
theorem columnConjugation_mul (r : K →* Module.End ℂ V) (τ : K →* Module.End ℂ Z) (g h : K) (A : Z →ₗ[ℂ] V) : columnConjugation r τ (g * h) A = columnConjugation r τ g (columnConjugation r τ h A) := by
  ext x
  simp only [columnConjugation_apply, _root_.mul_inv_rev, map_mul, Module.End.mul_apply]

end BMSZ.Theory.Paper.JAMS

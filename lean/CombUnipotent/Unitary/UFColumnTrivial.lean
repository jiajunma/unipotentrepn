import CombUnipotent.Unitary.UFColumnEval
import CombUnipotent.Unitary.UFColumnModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical ComplexConjugate InnerProductSpace

variable {K I J Z V H Y : Type} [Group K] [TopologicalSpace K]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The scalar component of the diagonal translate is the inverse coefficient. -/
theorem columnConjugation_trivial (τ : K →* Module.End ℂ Z) (ℓ : Z →ₗ[ℂ] ℂ) (k : K) (v : Z) : columnConjugation (1 : K →* Module.End ℂ ℂ) τ k ℓ v = ℓ (τ k⁻¹ v) := by
  rw [columnConjugation_apply]
  simp

end BMSZ.Theory.Paper.JAMS

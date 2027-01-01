import CombUnipotent.Unitary.UFColumnEval
import CombUnipotent.Unitary.UFColumnModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical ComplexConjugate InnerProductSpace

variable {K I J Z V H Y : Type} [Group K] [TopologicalSpace K]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Translation of operators preserves complex scalar multiplication. -/
theorem columnConjugation_smul (r : K →* Module.End ℂ V) (τ : K →* Module.End ℂ Z) (k : K) (c : ℂ) (A : Z →ₗ[ℂ] V) :
    columnConjugation r τ k (c • A) = c • columnConjugation r τ k A := by
  ext x
  simp only [columnConjugation_apply, LinearMap.smul_apply, map_smul]

end BMSZ.Theory.Paper.JAMS

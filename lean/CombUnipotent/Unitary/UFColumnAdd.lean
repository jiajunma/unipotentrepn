import CombUnipotent.Unitary.UFColumnEval
import CombUnipotent.Unitary.UFColumnModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical ComplexConjugate InnerProductSpace

variable {K I J Z V H Y : Type} [Group K] [TopologicalSpace K]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Translation of operators preserves addition. -/
theorem columnConjugation_add (r : K →* Module.End ℂ V) (τ : K →* Module.End ℂ Z) (k : K) (A B : Z →ₗ[ℂ] V) :
    columnConjugation r τ k (A + B) = columnConjugation r τ k A + columnConjugation r τ k B := by
  ext x
  simp only [columnConjugation_apply, LinearMap.add_apply, map_add]

end BMSZ.Theory.Paper.JAMS

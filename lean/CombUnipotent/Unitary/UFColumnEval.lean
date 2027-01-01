import CombUnipotent.Unitary.UFColumnModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical ComplexConjugate InnerProductSpace

variable {K I J Z V H Y : Type} [Group K] [TopologicalSpace K]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The action on maps uses the inverse on the source. -/
theorem columnConjugation_apply (r : K →* Module.End ℂ V) (τ : K →* Module.End ℂ Z) (k : K)
    (A : Z →ₗ[ℂ] V) (x : Z) :
    columnConjugation r τ k A x = r k (A (τ k⁻¹ x)) := by
  simp [columnConjugation]

end BMSZ.Theory.Paper.JAMS

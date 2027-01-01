import CombUnipotent.Unitary.UFColumnModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical ComplexConjugate InnerProductSpace

variable {K I J Z V H Y : Type} [Group K] [TopologicalSpace K]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The map with fixed row evaluates by scalar multiplication. -/
theorem columnTensor_apply (ℓ : Z →ₗ[ℂ] ℂ) (w : V) (x : Z) : columnTensor ℓ w x = ℓ x • w := by simp [columnTensor]

end BMSZ.Theory.Paper.JAMS

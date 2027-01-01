import CombUnipotent.Unitary.UFColumnTensor
import CombUnipotent.Unitary.UFColumnModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical ComplexConjugate InnerProductSpace

variable {K I J Z V H Y : Type} [Group K] [TopologicalSpace K]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The operator depends additively on the vector. -/
theorem columnTensor_add (ℓ : Z →ₗ[ℂ] ℂ) (u w : V) : columnTensor ℓ (u + w) = columnTensor ℓ u + columnTensor ℓ w := by
  ext x
  simp only [LinearMap.add_apply, columnTensor_apply]
  exact smul_add _ _ _

end BMSZ.Theory.Paper.JAMS

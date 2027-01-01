import CombUnipotent.Unitary.UFColumnTensor
import CombUnipotent.Unitary.UFColumnModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical ComplexConjugate InnerProductSpace

variable {K I J Z V H Y : Type} [Group K] [TopologicalSpace K]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The operator depends complex linearly on the vector. -/
theorem columnTensor_smul (ℓ : Z →ₗ[ℂ] ℂ) (c : ℂ) (w : V) :
    columnTensor ℓ (c • w) = c • columnTensor ℓ w := by
  ext x
  simp only [LinearMap.smul_apply, columnTensor_apply]
  exact smul_comm (ℓ x) c w

end BMSZ.Theory.Paper.JAMS

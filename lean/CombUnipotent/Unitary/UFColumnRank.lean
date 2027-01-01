import CombUnipotent.Unitary.UFColumnEval
import CombUnipotent.Unitary.UFColumnTensor
import CombUnipotent.Unitary.UFColumnModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical ComplexConjugate InnerProductSpace

variable {K I J Z V H Y : Type} [Group K] [TopologicalSpace K]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A translated rank-one map evaluates to the same coefficient times the translated vector. -/
theorem columnConjugation_tensor (r : K →* Module.End ℂ V) (τ : K →* Module.End ℂ Z) (ℓ : Z →ₗ[ℂ] ℂ) (w : V) (k : K) (v : Z) :
    columnConjugation r τ k (columnTensor ℓ w) v = ℓ (τ k⁻¹ v) • r k w := by
  rw [columnConjugation_apply, columnTensor_apply]
  exact map_smul (r k) (ℓ (τ k⁻¹ v)) w

end BMSZ.Theory.Paper.JAMS

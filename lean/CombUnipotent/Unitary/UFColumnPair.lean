import CombUnipotent.Unitary.UFColumnTrivial
import CombUnipotent.Unitary.UFColumnRank
import CombUnipotent.Unitary.UFColumnModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical ComplexConjugate InnerProductSpace

variable {K I J Z V H Y : Type} [Group K] [TopologicalSpace K]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A real-valued coefficient supplies simultaneous scalar and vector translates. -/
theorem columnConjugation_pair (r : K →* Module.End ℂ H) (τ : K →* Module.End ℂ Z) (ℓ : Z →ₗ[ℂ] ℂ) (v : Z) (t : K → ℝ) (h : ∀ k : K, ℓ (τ k⁻¹ v) = ((t k : ℝ) : ℂ)) (k : K) (w : H) : columnConjugation (1 : K →* Module.End ℂ ℂ) τ k ℓ v = ((t k : ℝ) : ℂ) ∧ columnConjugation r τ k (columnTensor ℓ w) v = t k • r k w := by
  constructor
  · rw [columnConjugation_trivial, h k]
  · rw [columnConjugation_tensor, h k, Complex.coe_smul]

end BMSZ.Theory.Paper.JAMS

import CombUnipotent.Unitary.UFColumnIff
import CombUnipotent.Unitary.UFColumnModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical ComplexConjugate InnerProductSpace

variable {K I J Z V H Y : Type} [Group K] [TopologicalSpace K]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The normalized evaluation of a fixed-valued map supplies the intertwiner hypothesis. -/
theorem columnConjugation_fixed_image (r : K →* Module.End ℂ H) (τ : K →* Module.End ℂ Z) (ℓ : Z →ₗ[ℂ] ℂ) (v : Z) (P : (Z →ₗ[ℂ] H) → (Z →ₗ[ℂ] H)) (hf : ∀ A k, columnConjugation r τ k (P A) = P A) (w : Y → H) (c : ℝ) (hc : 0 < c) : ∀ z : Y, ∃ A : Z →ₗ[ℂ] H, (∀ k u, A (τ k u) = r k (A u)) ∧ c • (c⁻¹ • P (columnTensor ℓ (w z)) v) = A v := by
  intro z
  refine ⟨P (columnTensor ℓ (w z)), ?_, ?_⟩
  · exact (columnConjugation_iff r τ _).mp (hf _)
  · rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hc), one_smul]

end BMSZ.Theory.Paper.JAMS

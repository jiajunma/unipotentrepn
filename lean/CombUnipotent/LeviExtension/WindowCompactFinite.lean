import CombUnipotent.LeviExtension.VectorMean

/-! # The range of P lies in the finite-dimensional subspace Z -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] (P : End ℂ V)

/-- The range of P lies in the finite-dimensional subspace Z. -/
theorem window_compact_finite (Z : Submodule ℂ V) [FiniteDimensional ℂ Z] (h : ∀ x, P x ∈ Z) : FiniteDimensional ℂ (LinearMap.range P) := by
  have hle : LinearMap.range P ≤ Z := by
    intro y hy
    rcases hy with ⟨x, rfl⟩
    exact h x
  exact Submodule.finiteDimensional_of_le hle

end BMSZ.Theory.LeviExtension.CompactBase

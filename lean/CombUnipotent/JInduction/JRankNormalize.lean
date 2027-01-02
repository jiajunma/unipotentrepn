import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- A nonzero row takes the value one. -/
theorem rank_column_normalize (ℓ : V →ₗ[ℂ] ℂ) (hl : ℓ ≠ 0) : ∃ x, ℓ x = 1 := by
  obtain ⟨y, hy⟩ : ∃ y, ℓ y ≠ 0 := by
    by_contra h
    push_neg at h
    apply hl
    apply LinearMap.ext
    intro v
    simpa using h v
  refine ⟨(ℓ y)⁻¹ • y, ?_⟩
  rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hy]

end BMSZ.Counting.JInduction

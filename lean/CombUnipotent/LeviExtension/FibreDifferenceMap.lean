import CombUnipotent.LeviExtension.PointRangeQuotient

/-! # Mapping the range of a single intertwined operator along a surjection gives the target range -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module

variable {Ω M Z I J : Type} [Field Ω] [AddCommGroup M] [Module Ω M]
    [AddCommGroup Z] [Module Ω Z]

/-- Mapping the range of a single intertwined operator along a surjection gives the target range. -/
theorem fibre_difference_map (e : M →ₗ[Ω] Z) (he : Function.Surjective e)
    (A : End Ω M) (B : End Ω Z) (h : ∀ x, e (A x) = B (e x)) :
    (LinearMap.range A).map e = LinearMap.range B := by
  apply le_antisymm
  · intro z hz
    rcases hz with ⟨y, hy, rfl⟩
    rcases hy with ⟨x, rfl⟩
    exact ⟨e x, (h x).symm⟩
  · intro z hz
    rcases hz with ⟨w, rfl⟩
    rcases he w with ⟨x, hx⟩
    refine ⟨A x, ⟨x, rfl⟩, ?_⟩
    rw [← hx]
    exact h x

end BMSZ.Theory.LeviExtension.Effective

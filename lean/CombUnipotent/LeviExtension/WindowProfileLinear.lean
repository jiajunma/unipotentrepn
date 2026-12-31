import CombUnipotent.LeviExtension.VectorMean

/-! # The pointwise evaluation map is linear -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {K V : Type} [Group K] [AddCommGroup V] [Module ℂ V]
    (r : K →* End ℂ V) (x : V)

/-- The pointwise evaluation map is linear. -/
theorem window_profile_linear : ∃ L : Dual ℂ V →ₗ[ℂ] (K → ℂ), ∀ (l : Dual ℂ V) (k : K), L l k = l (r k x) := by
  refine ⟨{ toFun := fun l k => l (r k x), map_add' := ?_, map_smul' := ?_ }, ?_⟩
  · intro l₁ l₂
    funext k
    simp
  · intro a l
    funext k
    simp
  · intro l k
    rfl

end BMSZ.Theory.LeviExtension.CompactBase

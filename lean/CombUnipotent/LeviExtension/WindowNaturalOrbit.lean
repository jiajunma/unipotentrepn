import CombUnipotent.LeviExtension.VectorMean

/-! # The orbit function is linear in the vector -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {K V : Type} [Group K] [AddCommGroup V] [Module ℂ V]
    (r : K →* End ℂ V) (R : Dual ℂ (K → ℂ))

/-- The orbit function is linear in the vector. -/
theorem window_natural_orbit : ∃ L : V →ₗ[ℂ] (K → V), ∀ x k, L x k = r k x := by
  refine ⟨{ toFun := fun x k ↦ r k x
            map_add' := ?_
            map_smul' := ?_ }, ?_⟩
  · intro x y
    funext k
    exact map_add (r k) x y
  · intro c x
    funext k
    exact map_smul (r k) c x
  · intro x k
    rfl

end BMSZ.Theory.LeviExtension.CompactBase

import CombUnipotent.LeviExtension.WindowNaturalOrbit
import CombUnipotent.LeviExtension.VectorMean

/-! # The orbit linear map and the vector mean give a single averaging endomorphism -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {K V : Type} [Group K] [AddCommGroup V] [Module ℂ V]
    (r : K →* End ℂ V) (R : Dual ℂ (K → ℂ))

/-- The orbit linear map and the vector mean give a single averaging endomorphism. -/
theorem window_natural_action (hf : ∀ x : V, FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : K ↦ r k x))) : ∃ P : End ℂ V, ∀ (x : V) (l : Dual ℂ V), l (P x) = R (fun k ↦ l (r k x)) := by
  obtain ⟨M, hM⟩ := vector_mean V R
  obtain ⟨L, hL⟩ := window_natural_orbit r
  refine ⟨M.comp L, fun x l ↦ ?_⟩
  have hLx : L x = fun k : K ↦ r k x := funext fun k ↦ hL x k
  rw [LinearMap.comp_apply, hLx]
  exact hM (fun k : K ↦ r k x) (hf x) l

end BMSZ.Theory.LeviExtension.CompactBase

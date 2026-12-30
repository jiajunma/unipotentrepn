import CombUnipotent.LeviExtension.RegularPost

/-! # Regularity can be tested after an injective linear map of value spaces -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {G U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {A : Subalgebra ℂ (G → ℂ)} {Ω : Type} [Field Ω] [Algebra ℂ Ω]

/-- Regularity can be tested after an injective linear map of value spaces. -/
theorem regular_descent (L : U →ₗ[ℂ] W) (hL : Function.Injective L)
    {y : G → U} (hy : (fun g ↦ L (y g)) ∈ regular A W) :
    y ∈ regular A U := by
  obtain ⟨d, hd⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hL)
  have hpost := regular_post hy d
  have hleft : ∀ u : U, d (L u) = u := by
    intro u
    simpa using DFunLike.congr_fun hd u
  have hfun : (fun g ↦ d (L (y g))) = y := by
    funext g
    exact hleft (y g)
  rw [hfun] at hpost
  exact hpost

end BMSZ.Theory.LeviExtension.CompactBase

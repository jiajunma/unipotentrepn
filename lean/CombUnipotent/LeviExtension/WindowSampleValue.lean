import CombUnipotent.LeviExtension.VectorMean

/-! # Double-dual evaluation gives the representing vector -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {K : Type} (W : Submodule ℂ (K → ℂ)) [FiniteDimensional ℂ W]

/-- Double-dual evaluation gives the representing vector. -/
theorem window_sample_value (l : Dual ℂ (Dual ℂ W)) : ∃ b : W, ∀ g : K, l (((LinearMap.proj g : (K → ℂ) →ₗ[ℂ] ℂ).comp W.subtype)) = b.val g := by
  refine ⟨(Module.evalEquiv ℂ W).symm l, ?_⟩
  intro g
  exact (Module.apply_evalEquiv_symm_apply ℂ W
    ((LinearMap.proj g : (K → ℂ) →ₗ[ℂ] ℂ).comp W.subtype) l).symm

end BMSZ.Theory.LeviExtension.CompactBase

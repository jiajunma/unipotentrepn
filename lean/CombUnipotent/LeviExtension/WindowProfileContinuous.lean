import CombUnipotent.LeviExtension.VectorMean

/-! # Continuity extends to the supremum of the submodules -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {K ι : Type} [Group K] [TopologicalSpace K] [Finite ι] (W : ι → Submodule ℂ (K → ℂ))

/-- Continuity extends to the supremum of the submodules. -/
theorem window_profile_continuous {K ι : Type} [Group K] [TopologicalSpace K] [Finite ι] (W : ι → Submodule ℂ (K → ℂ)) (hc : ∀ i, ∀ f ∈ W i, Continuous f) : ∀ f ∈ (⨆ i, W i), Continuous f := by
  intro f hf
  refine Submodule.iSup_induction W (motive := fun g ↦ Continuous g) hf ?_ ?_ ?_
  · intro i g hg
    exact hc i g hg
  · exact continuous_const
  · intro g₁ g₂ hg₁ hg₂
    simpa using hg₁.add hg₂

end BMSZ.Theory.LeviExtension.CompactBase

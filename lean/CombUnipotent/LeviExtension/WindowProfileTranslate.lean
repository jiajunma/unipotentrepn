import CombUnipotent.LeviExtension.VectorMean

/-! # Left translation preserves the supremum of the submodules -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {K ι : Type} [Group K] [TopologicalSpace K] [Finite ι] (W : ι → Submodule ℂ (K → ℂ))

/-- Left translation preserves the supremum of the submodules. -/
theorem window_profile_translate (hw : ∀ i, ∀ h : K, ∀ f ∈ W i, (fun g ↦ f (h * g)) ∈ W i) : ∀ h : K, ∀ f ∈ (⨆ i, W i), (fun g ↦ f (h * g)) ∈ (⨆ i, W i) := by
  intro h f hf
  refine Submodule.iSup_induction W
    (motive := fun f ↦ (fun g ↦ f (h * g)) ∈ (⨆ i, W i)) hf ?_ ?_ ?_
  · intro i f hf
    exact (le_iSup W i) (hw i h f hf)
  · exact (⨆ i, W i).zero_mem
  · intro f g hf hg
    have hfg : (fun x ↦ (f + g) (h * x)) =
        (fun x ↦ f (h * x)) + (fun x ↦ g (h * x)) := by
      funext x
      rfl
    rw [hfg]
    exact (⨆ i, W i).add_mem hf hg

end BMSZ.Theory.LeviExtension.CompactBase

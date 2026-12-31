import CombUnipotent.LeviExtension.WindowProfileTranslate
import CombUnipotent.LeviExtension.WindowProfileContinuous
import CombUnipotent.LeviExtension.VectorMean

/-! # The finite supremum of the profile spaces has all four required properties -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {K ι : Type} [Group K] [TopologicalSpace K] [Finite ι] (W : ι → Submodule ℂ (K → ℂ))

/-- The finite supremum of the profile spaces has all four required properties. -/
theorem window_profile_sum (hf : ∀ i, FiniteDimensional ℂ (W i)) (hw : ∀ i, ∀ h : K, ∀ f ∈ W i, (fun g ↦ f (h * g)) ∈ W i) (hc : ∀ i, ∀ f ∈ W i, Continuous f) : ∃ S : Submodule ℂ (K → ℂ), FiniteDimensional ℂ S ∧ (∀ h : K, ∀ f ∈ S, (fun g ↦ f (h * g)) ∈ S) ∧ (∀ f ∈ S, Continuous f) ∧ (∀ i, W i ≤ S) := by
  classical
  haveI : ∀ i, FiniteDimensional ℂ (W i) := hf
  refine ⟨⨆ i, W i, ?_, ?_, ?_, ?_⟩
  · infer_instance
  · exact window_profile_translate W hw
  · exact window_profile_continuous W hc
  · exact fun i ↦ le_iSup W i

end BMSZ.Theory.LeviExtension.CompactBase

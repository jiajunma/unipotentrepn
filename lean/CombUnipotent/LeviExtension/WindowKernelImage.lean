import CombUnipotent.LeviExtension.WindowKernelMembership
import CombUnipotent.LeviExtension.WindowKernelMean
import CombUnipotent.LeviExtension.VectorMean

/-! # The kernel image lies in W -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {K : Type} [Group K] (W : Submodule ℂ (K → ℂ)) {n : ℕ}
    (a : Fin n → K) (b : Fin n → W) (M : Dual ℂ (K → ℂ))
    [FiniteDimensional ℂ W]

/-- The kernel image lies in W. -/
theorem window_kernel_image
    (hw : ∀ h : K, ∀ f ∈ W, (fun g ↦ f (h * g)) ∈ W)
    (f : K → ℂ) :
    (fun g ↦ M (fun t ↦ ∑ i, f (t * a i) * (b i).val (t⁻¹ * g))) ∈ W := by
  refine window_kernel_mean (W := W) (M := M)
    (fun t g ↦ ∑ i, f (t * a i) * (b i).val (t⁻¹ * g)) ?_
  intro t
  exact window_kernel_membership (W := W) (a := a) (b := b) hw f t

end BMSZ.Theory.LeviExtension.CompactBase

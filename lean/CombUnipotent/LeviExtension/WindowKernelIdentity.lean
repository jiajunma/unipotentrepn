import CombUnipotent.LeviExtension.WindowKernelEntry
import CombUnipotent.LeviExtension.VectorMean

/-! # The window sum is constant and evaluation by M gives its value -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {K : Type} [Group K] (W : Submodule ℂ (K → ℂ)) {n : ℕ}
    (a : Fin n → K) (b : Fin n → W) (M : Dual ℂ (K → ℂ))

/-- The window sum is constant and evaluation by M gives its value. -/
theorem window_kernel_identity (hw : ∀ h : K, ∀ f ∈ W, (fun g ↦ f (h * g)) ∈ W) (hs : ∀ (f : K → ℂ), f ∈ W → ∀ g, f g = ∑ i, f (a i) * (b i).val g) (hm : ∀ c : ℂ, M (fun _ ↦ c) = c) (R : Dual ℂ (K → ℂ)) (hr : ∀ f, R f = M (fun t ↦ ∑ i, f (t * a i) * (b i).val t⁻¹)) (f : K → ℂ) (hf : f ∈ W) : R f = f 1 := by
  have hfun : (fun t ↦ ∑ i, f (t * a i) * (b i).val t⁻¹) = (fun _ ↦ f 1) := by
    funext t
    exact window_kernel_entry (W := W) (a := a) (b := b) hw hs f hf t
  rw [hr f, hfun, hm]

end BMSZ.Theory.LeviExtension.CompactBase

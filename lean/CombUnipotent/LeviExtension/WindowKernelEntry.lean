import CombUnipotent.LeviExtension.VectorMean

/-! # Left translation and evaluation at t⁻¹ give the kernel entry -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {K : Type} [Group K] (W : Submodule ℂ (K → ℂ)) {n : ℕ}
    (a : Fin n → K) (b : Fin n → W) (M : Dual ℂ (K → ℂ))

/-- Left translation and evaluation at t⁻¹ give the kernel entry. -/
theorem window_kernel_entry (hw : ∀ h : K, ∀ f ∈ W, (fun g ↦ f (h * g)) ∈ W) (hs : ∀ (f : K → ℂ), f ∈ W → ∀ g, f g = ∑ i, f (a i) * (b i).val g) (f : K → ℂ) (hf : f ∈ W) (t : K) : (∑ i, f (t * a i) * (b i).val t⁻¹) = f 1 := by
  have hmem : (fun g : K ↦ f (t * g)) ∈ W := hw t f hf
  have h := hs (fun g : K ↦ f (t * g)) hmem t⁻¹
  simpa only [mul_inv_cancel] using h.symm

end BMSZ.Theory.LeviExtension.CompactBase

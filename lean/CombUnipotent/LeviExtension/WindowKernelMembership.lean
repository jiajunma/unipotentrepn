import CombUnipotent.LeviExtension.VectorMean

/-! # The stated translated kernel sum belongs to W -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {K : Type} [Group K] (W : Submodule ℂ (K → ℂ)) {n : ℕ}
    (a : Fin n → K) (b : Fin n → W) (M : Dual ℂ (K → ℂ))
    [FiniteDimensional ℂ W]

/-- The stated translated kernel sum belongs to W. -/
theorem window_kernel_membership
    (hw : ∀ h : K, ∀ f ∈ W, (fun g ↦ f (h * g)) ∈ W)
    (f : K → ℂ) (t : K) :
    (fun g ↦ ∑ i, f (t * a i) * (b i).val (t⁻¹ * g)) ∈ W := by
  have hmem : (∑ i, f (t * a i) • (fun g : K ↦ (b i).val (t⁻¹ * g))) ∈ W := by
    apply W.sum_mem
    intro i hi
    exact W.smul_mem (f (t * a i)) (hw t⁻¹ (b i).val (b i).property)
  have heq :
      (fun g ↦ ∑ i, f (t * a i) * (b i).val (t⁻¹ * g)) =
        ∑ i, f (t * a i) • (fun g : K ↦ (b i).val (t⁻¹ * g)) := by
    funext g
    simp [Finset.sum_apply]
  rw [heq]
  exact hmem

end BMSZ.Theory.LeviExtension.CompactBase

import CombUnipotent.LeviExtension.VectorMean

/-! # The summands agree by associativity and inverse cancellation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {K : Type} [Group K] (W : Submodule ℂ (K → ℂ)) {n : ℕ}
    (a : Fin n → K) (b : Fin n → W) (M : Dual ℂ (K → ℂ))
    [TopologicalSpace K] [IsTopologicalGroup K]

/-- The summands agree by associativity and inverse cancellation. -/
theorem window_translate_entry (f : K → ℂ) (g t : K) :
    (∑ i, f (g * (t * a i)) * (b i).val t⁻¹) =
      ∑ i, f (g * t * a i) * (b i).val ((g*t)⁻¹ * g) := by
  apply Finset.sum_congr rfl
  intro i hi
  have h₁ : g * (t * a i) = g * t * a i := (mul_assoc g t (a i)).symm
  have h₂ : (g * t)⁻¹ * g = t⁻¹ := by
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  rw [h₁, h₂]

end BMSZ.Theory.LeviExtension.CompactBase

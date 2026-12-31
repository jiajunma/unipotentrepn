import CombUnipotent.LeviExtension.VectorMean

/-! # The displayed kernel formula defines a dual vector -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {K : Type} [Group K] (W : Submodule ℂ (K → ℂ)) {n : ℕ}
    (a : Fin n → K) (b : Fin n → W) (M : Dual ℂ (K → ℂ))

/-- The displayed kernel formula defines a dual vector. -/
theorem window_kernel_linear :
    ∃ R : Dual ℂ (K → ℂ), ∀ f : K → ℂ, R f = M (fun t ↦ ∑ i, f (t * a i) * (b i).val t⁻¹) := by
  let R : Dual ℂ (K → ℂ) :=
    { toFun := fun f => M (fun t ↦ ∑ i, f (t * a i) * (b i).val t⁻¹)
      map_add' := by
        intro f g
        have h :
            (fun t ↦ ∑ i, (f + g) (t * a i) * (b i).val t⁻¹) =
              (fun t ↦ ∑ i, f (t * a i) * (b i).val t⁻¹) +
                (fun t ↦ ∑ i, g (t * a i) * (b i).val t⁻¹) := by
          funext t
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        rw [h, map_add]
      map_smul' := by
        intro c f
        have h :
            (fun t ↦ ∑ i, (c • f) (t * a i) * (b i).val t⁻¹) =
              c • (fun t ↦ ∑ i, f (t * a i) * (b i).val t⁻¹) := by
          funext t
          simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
        rw [h, map_smul]
        rfl }
  refine ⟨R, ?_⟩
  intro f
  rfl

end BMSZ.Theory.LeviExtension.CompactBase

import CombUnipotent.LeviExtension.RegularPost
import CombUnipotent.LeviExtension.RegularOperator
import CombUnipotent.LeviExtension.RegularPointMap

/-! # Base change preserves vectorwise regularity on tensor products -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {G Ω : Type} [Field Ω] [Algebra ℂ Ω] {A : Subalgebra ℂ (G → ℂ)}
    {M : Type} [AddCommGroup M] [Module ℂ M]

/-- Base change preserves vectorwise regularity on tensor products. -/
theorem regular_omega_vector_mem
    (T : G → End ℂ M)
    (hT : ∀ m : M, (fun g ↦ T g m) ∈ regular A M)
    (x : Ω ⊗[ℂ] M) :
    (fun g ↦ (T g).baseChange Ω x) ∈ regular A (Ω ⊗[ℂ] M) := by
  induction x using TensorProduct.induction_on with
  | zero =>
      have h : (fun g : G ↦ (T g).baseChange Ω (0 : Ω ⊗[ℂ] M)) =
          (0 : G → Ω ⊗[ℂ] M) := by
        funext g
        exact map_zero ((T g).baseChange Ω)
      rw [h]
      exact (regular A (Ω ⊗[ℂ] M)).zero_mem
  | tmul z m =>
      let L : M →ₗ[ℂ] Ω ⊗[ℂ] M := TensorProduct.mk ℂ Ω M z
      have h : (fun g : G ↦ (T g).baseChange Ω (z ⊗ₜ[ℂ] m)) =
          (fun g ↦ L (T g m)) := by
        funext g
        change (T g).baseChange Ω (z ⊗ₜ[ℂ] m) = z ⊗ₜ[ℂ] T g m
        rw [LinearMap.baseChange_tmul]
      rw [h]
      exact regular_post (hT m) L
  | add y₁ y₂ hy₁ hy₂ =>
      have h : (fun g : G ↦ (T g).baseChange Ω (y₁ + y₂)) =
          (fun g ↦ (T g).baseChange Ω y₁) +
            (fun g ↦ (T g).baseChange Ω y₂) := by
        funext g
        exact map_add ((T g).baseChange Ω) y₁ y₂
      rw [h]
      exact (regular A (Ω ⊗[ℂ] M)).add_mem hy₁ hy₂

end BMSZ.Theory.LeviExtension.CompactBase

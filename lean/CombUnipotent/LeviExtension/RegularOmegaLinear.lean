import CombUnipotent.LeviExtension.RegularPointPost
import CombUnipotent.LeviExtension.RegularOmegaPoint

/-! # The regular point map is linear after applying L and collapsing pure tensors -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {G Ω : Type} [Field Ω] [Algebra ℂ Ω] {A : Subalgebra ℂ (G → ℂ)}
    {Z : Type} [AddCommGroup Z] [Module ℂ Z] [Module Ω Z]
    [IsScalarTower ℂ Ω Z]

/-- The regular point map is linear after applying L and collapsing pure tensors. -/
theorem regular_omega_linear (χ : A →ₐ[ℂ] Ω) {M : Type} [AddCommGroup M] [Module ℂ M]
    {f : G → M} (hf : f ∈ regular A M) (L : M →ₗ[ℂ] Z) :
    regularOmegaPoint χ Z (fun g ↦ L (f g)) = L.liftBaseChange Ω (regularPointMap χ M f) := by
  have h (t : Ω ⊗[ℂ] M) :
      (((LinearMap.id : Z →ₗ[ℂ] Z).liftBaseChange Ω).restrictScalars ℂ)
          (L.baseChange Ω t) =
        L.liftBaseChange Ω t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul ω m => simp
    | add t₁ t₂ ht₁ ht₂ =>
        simp only [map_add, ht₁, ht₂]
  change (((LinearMap.id : Z →ₗ[ℂ] Z).liftBaseChange Ω).restrictScalars ℂ)
    (regularPointMap χ Z (fun g ↦ L (f g))) = _
  rw [regular_point_post χ L hf]
  exact h _

end BMSZ.Theory.LeviExtension.CompactBase

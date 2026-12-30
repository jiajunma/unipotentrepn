import CombUnipotent.LeviExtension.TensorFunctions

/-! # All vector functions obtained from regular tensors are regular -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {G U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {A : Subalgebra ℂ (G → ℂ)} {Ω : Type} [Field Ω] [Algebra ℂ Ω]

/-- All vector functions obtained from regular tensors are regular. -/
theorem tensor_regular_image (t : A ⊗[ℂ] U) :
    tensorFunctions A U t ∈ regular A U := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy
  | tmul a u =>
      have hu : Function.const G u ∈ regular A U := by
        exact Submodule.subset_span (Set.mem_range_self u)
      have heq : tensorFunctions A U (a ⊗ₜ[ℂ] u) = a • Function.const G u := by
        funext g
        rfl
      rw [heq]
      exact Submodule.smul_mem _ a hu

end BMSZ.Theory.LeviExtension.CompactBase

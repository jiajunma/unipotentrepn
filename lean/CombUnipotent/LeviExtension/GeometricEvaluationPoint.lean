import CombUnipotent.LeviExtension.RegularPointTensor
import CombUnipotent.LeviExtension.TensorRegularLift

/-! # At a complex point the geometric value is scalar extension of ordinary evaluation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {G U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {A : Subalgebra ℂ (G → ℂ)} {Ω : Type} [Field Ω] [Algebra ℂ Ω]

/-- At a complex point the geometric value is scalar extension of ordinary evaluation. -/
theorem geometric_evaluation_point (χ : A →ₐ[ℂ] Ω) (g : G)
    (hg : ∀ b : A, χ b = algebraMap ℂ Ω (b.val g))
    {y : G → U} (hy : y ∈ regular A U) :
    regularPointMap χ U y = (1 : Ω) ⊗ₜ[ℂ] y g := by
  obtain ⟨t, rfl⟩ := tensor_regular_lift hy
  rw [regular_point_tensor]
  clear hy
  induction t
  case tmul a u =>
    change χ a ⊗ₜ[ℂ] u = (1 : Ω) ⊗ₜ[ℂ] (a.val g • u)
    have hχ : χ a = a.val g • (1 : Ω) := by
      rw [hg a, Algebra.smul_def, mul_one]
    rw [hχ]
    simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul]
  case add x y ihx ihy =>
    simp only [map_add, Pi.add_apply, ihx, ihy, TensorProduct.tmul_add]

end BMSZ.Theory.LeviExtension.CompactBase

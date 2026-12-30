import CombUnipotent.LeviExtension.EntryTensorForward
import CombUnipotent.LeviExtension.EntryTensorEquivalence

/-! # A kernel scalar gives a zero pure tensor after balancing -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable (Ω A N : Type) [Field Ω] [Algebra ℂ Ω] [CommRing A] [Algebra ℂ A]
    [Algebra A Ω] [IsScalarTower ℂ A Ω]
    [AddCommGroup N] [Module ℂ N] [Module A N] [IsScalarTower ℂ A N]


/-- A kernel scalar gives a zero pure tensor after balancing. -/
theorem fibre_tensor_value (χ : A →ₐ[ℂ] ℂ) (hχ : ∀ a : A, algebraMap A Ω a = algebraMap ℂ Ω (χ a)) (a : A) (ha : a ∈ RingHom.ker χ.toRingHom) (n : N) : (1 : Ω) ⊗ₜ[A] (a • n) = 0 := by
  have hχa : χ a = 0 := RingHom.mem_ker.mp ha
  rw [← TensorProduct.smul_tmul, Algebra.smul_def, hχ, hχa]
  simp

end BMSZ.Theory.LeviExtension.Effective

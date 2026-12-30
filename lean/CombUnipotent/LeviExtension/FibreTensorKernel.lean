import CombUnipotent.LeviExtension.FibreTensorValue
import CombUnipotent.LeviExtension.EntryTensorEquivalence

/-! # Kill the kernel ideal action using tensor balancing -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable (Ω A N : Type) [Field Ω] [Algebra ℂ Ω] [CommRing A] [Algebra ℂ A]
    [Algebra A Ω] [IsScalarTower ℂ A Ω]
    [AddCommGroup N] [Module ℂ N] [Module A N] [IsScalarTower ℂ A N]


/-- Kill the kernel ideal action using tensor balancing -/
theorem fibre_tensor_kernel (χ : A →ₐ[ℂ] ℂ)
    (hχ : ∀ a : A, algebraMap A Ω a = algebraMap ℂ Ω (χ a))
    (f : N →ₗ[ℂ] (Ω ⊗[A] N))
    (hf : ∀ n : N, f n = (1 : Ω) ⊗ₜ[A] n) :
    (RingHom.ker χ.toRingHom • (⊤ : Submodule A N)).restrictScalars ℂ ≤
      LinearMap.ker f := by
  intro x hx
  change x ∈ (RingHom.ker χ.toRingHom • (⊤ : Submodule A N)) at hx
  change f x = 0
  apply Submodule.smul_induction_on (p := fun m => f m = 0) hx
  all_goals
    first
      | (intro a ha n hn
         rw [hf]
         exact fibre_tensor_value Ω A N χ hχ a ha n)
      | exact map_zero f
      | (intro u v hu hv
         simp [map_add, hu, hv])

end BMSZ.Theory.LeviExtension.Effective

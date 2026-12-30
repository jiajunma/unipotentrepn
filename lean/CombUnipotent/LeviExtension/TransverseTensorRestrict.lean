import CombUnipotent.LeviExtension.TransverseTensorBalanced
import CombUnipotent.Orbit.Eigenflag.PunctureRank
import Mathlib.RingTheory.Localization.BaseChange
import CombUnipotent.LeviExtension.EntryTensorEquivalence

/-! # Surjectivity supplies the compatible scalar action for tensor restriction -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open BMSZ.Orbit.Eigenflag

variable (P A Ω N : Type) [CommRing P] [CommRing A] [Field Ω] [Algebra P A]
    [Algebra P Ω] [Algebra A Ω] [IsScalarTower P A Ω]
    [AddCommGroup N] [Module P N] [Module A N] [IsScalarTower P A N]


/-- Surjectivity supplies the compatible scalar action for tensor restriction. -/
theorem transverse_tensor_restrict (hπ : Function.Surjective (algebraMap P A)) : ∃ e : (Ω ⊗[A] N) ≃ₗ[Ω] (Ω ⊗[P] N), ∀ (z : Ω) (n : N), e (z ⊗ₜ[A] n) = z ⊗ₜ[P] n := by
  letI : TensorProduct.CompatibleSMul P A Ω N :=
    transverse_tensor_balanced P A Ω N hπ
  refine ⟨TensorProduct.equivOfCompatibleSMul P A Ω Ω N, ?_⟩
  intro z n
  rfl

end BMSZ.Theory.LeviExtension.Effective

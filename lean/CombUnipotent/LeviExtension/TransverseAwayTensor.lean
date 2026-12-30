import CombUnipotent.LeviExtension.EntryTensorEquivalence
import CombUnipotent.Orbit.Eigenflag.PunctureRank
import Mathlib.RingTheory.Localization.BaseChange

/-! # Localize tensor balancing and apply the compatible scalar equivalence -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open BMSZ.Orbit.Eigenflag

variable (P A Ω N : Type) [CommRing P] [CommRing A] [Field Ω] [Algebra P A]
    [Algebra P Ω] [Algebra A Ω] [IsScalarTower P A Ω]
    [AddCommGroup N] [Module P N] [Module A N] [IsScalarTower P A N]


/-- Localize tensor balancing and apply the compatible scalar equivalence. -/
theorem transverse_away_tensor (s : P) [IsLocalization.Away s A] :
    ∃ e : (Ω ⊗[A] N) ≃ₗ[Ω] (Ω ⊗[P] N),
      ∀ (z : Ω) (n : N), e (z ⊗ₜ[A] n) = z ⊗ₜ[P] n := by
  haveI : TensorProduct.CompatibleSMul P A Ω N :=
    IsLocalization.tensorProduct_compatibleSMul (Submonoid.powers s) A Ω N
  exact ⟨TensorProduct.equivOfCompatibleSMul P A Ω Ω N, fun z n => rfl⟩

end BMSZ.Theory.LeviExtension.Effective

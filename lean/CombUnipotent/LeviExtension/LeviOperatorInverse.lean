import CombUnipotent.LeviExtension.RegularOperatorInverse
import CombUnipotent.LeviExtension.MiddleTensorFibre
import CombUnipotent.LeviExtension.RegularPointApply

/-! # A monoid homomorphism makes group inverses act by inverse endomorphisms -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open scoped TensorProduct
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] {Q : ClassicalSpace V} {E : Submodule ℂ V}
    {s : Cover G Q} {H : Subgroup G}
    {Ω : Type} [Field Ω] [Algebra ℂ Ω]
    {N : Type} [AddCommGroup N] [Module ℂ N]
    [Module (Poly (middle Q E)) N] [IsScalarTower ℂ (Poly (middle Q E)) N]


/-- A monoid homomorphism makes group inverses act by inverse endomorphisms. -/
theorem levi_operator_inverse (ρ : H →* End ℂ N) :
    (∀ (h : H) (n : N), ρ h⁻¹ (ρ h n) = n) ∧
      ∀ (h : H) (n : N), ρ h (ρ h⁻¹ n) = n := by
  constructor
  · intro h n
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one] <;> rfl
  · intro h n
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one] <;> rfl

end BMSZ.Theory.LeviExtension.CompactBase

import CombUnipotent.LeviExtension.LeviOperatorRegular
import CombUnipotent.LeviExtension.MiddleTensorFibre
import CombUnipotent.LeviExtension.RegularOperatorInverse
import CombUnipotent.LeviExtension.RegularPointApply

/-! # Invert the generator identity and cancel the double inverse -/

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


/-- Invert the generator identity and cancel the double inverse. -/
theorem levi_point_generator (r : H → (middle Q E ≃ₗ[ℂ] middle Q E)) (ρ : H →* End ℂ N) (hgen : ∀ h : H, ∀ (b : Coordinate (middle Q E)) (n : N), ρ h⁻¹ ((MvPolynomial.X b : Poly (middle Q E)) • n) = (MvPolynomial.X (b.comp (r h).conj.toLinearMap) : Poly (middle Q E)) • ρ h⁻¹ n) : ∀ h : H, ∀ (b : Coordinate (middle Q E)) (n : N), ρ h ((MvPolynomial.X b : Poly (middle Q E)) • n) = (MvPolynomial.X (b.comp (r h⁻¹).conj.toLinearMap) : Poly (middle Q E)) • ρ h n := by
  intro h b n
  simpa only [inv_inv] using hgen h⁻¹ b n

end BMSZ.Theory.LeviExtension.CompactBase

import CombUnipotent.LeviExtension.LeviOperatorInverse
import CombUnipotent.LeviExtension.LeviPointGenerator
import CombUnipotent.LeviExtension.MiddleTranslateEquiv
import CombUnipotent.LeviExtension.LeviOperatorRegular
import CombUnipotent.LeviExtension.LeviConjugationInverse
import CombUnipotent.LeviExtension.LeviMiddleRegular
import CombUnipotent.LeviExtension.LeviConjugationRegular
import CombUnipotent.LeviExtension.MiddleTensorFibre
import CombUnipotent.LeviExtension.RegularOperatorInverse
import CombUnipotent.LeviExtension.RegularPointApply

/-! # Transport the middle fibre quotient along the regular operators -/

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


/-- Transport the middle fibre quotient along the regular operators. -/
theorem levi_fibre_quotient (hE : Isotropic Q E) (hs : ClassicalCover s) (hl : H ≤ levi s E) (r : H → (middle Q E ≃ₗ[ℂ] middle Q E)) (hr : ∀ h : H, ∀ x : middle Q E, ((r h) x : V) = s.rep h.val x) (ρ : H →* End ℂ N) (hρ : ∀ n, (fun h ↦ ρ h n) ∈ regular (leviRing s H) N) (hgen : ∀ h : H, ∀ (b : Coordinate (middle Q E)) (n : N), ρ h⁻¹ ((MvPolynomial.X b : Poly (middle Q E)) • n) = (MvPolynomial.X (b.comp (r h).conj.toLinearMap) : Poly (middle Q E)) • ρ h⁻¹ n) (ξ : leviRing s H →ₐ[ℂ] Ω) : ∀ x : Ω ⊗[ℂ] End ℂ (middle Q E), ∃ f : ((Ω ⊗[ℂ] N) ⧸ middleFibreRelations N (regularOperator (regularPointMap ξ (End ℂ (middle Q E))) (fun h : H ↦ (r h).conj.toLinearMap) x)) ≃ₗ[Ω] ((Ω ⊗[ℂ] N) ⧸ middleFibreRelations N x), ∀ m : Ω ⊗[ℂ] N, f ((middleFibreRelations N (regularOperator (regularPointMap ξ (End ℂ (middle Q E))) (fun h : H ↦ (r h).conj.toLinearMap) x)).mkQ m) = (middleFibreRelations N x).mkQ (regularOperator (regularPointMap ξ N) (fun h : H ↦ ρ h⁻¹) m) := by
  intro x
  exact middle_translate_equiv N ξ (fun h : H ↦ ρ h⁻¹)
    (fun h : H ↦ (r h).conj.toLinearMap)
    (levi_operator_regular hs ρ hρ) (levi_middle_regular hE hl r hr) hgen
    (fun h : H ↦ ρ h) (fun h : H ↦ (r h⁻¹).conj.toLinearMap)
    hρ (levi_conjugation_regular hE hs hl r hr)
    (levi_point_generator r ρ hgen)
    (levi_operator_inverse ρ).1 (levi_operator_inverse ρ).2
    (levi_conjugation_inverse r hr) x

end BMSZ.Theory.LeviExtension.CompactBase

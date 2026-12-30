import CombUnipotent.LeviExtension.LeviMiddleActionInverse
import CombUnipotent.LeviExtension.WittMiddleRestriction
import CombUnipotent.LeviExtension.WittMiddleConjugate
import CombUnipotent.LeviExtension.MiddleLiftSection
import CombUnipotent.LeviExtension.RegularInverseLift
import CombUnipotent.LeviExtension.RegularVectorRestriction
import CombUnipotent.LeviExtension.GeometricConjugationRegular
import CombUnipotent.LeviExtension.RegularPost

/-! # Conjugation by the inverse restriction cancels conjugation by the restriction -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open scoped TensorProduct
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] {Q : ClassicalSpace V} {E : Submodule ℂ V}
    {s : Cover G Q} {H : Subgroup G}


/-- Conjugation by the inverse restriction cancels conjugation by the restriction. -/
theorem levi_conjugation_inverse (r : H → (middle Q E ≃ₗ[ℂ] middle Q E)) (hr : ∀ h : H, ∀ x : middle Q E, ((r h) x : V) = s.rep h.val x) : ∀ (h : H) (y : End ℂ (middle Q E)), (r h⁻¹).conj.toLinearMap ((r h).conj.toLinearMap y) = y := by
  intro h y
  rw [levi_middle_action_inverse r hr h]
  apply LinearMap.ext
  intro v
  simp [LinearEquiv.conj_apply]

end BMSZ.Theory.LeviExtension.CompactBase

import CombUnipotent.LeviExtension.WittMiddleRestriction
import CombUnipotent.LeviExtension.WittMiddleConjugate
import CombUnipotent.LeviExtension.MiddleLiftSection
import CombUnipotent.LeviExtension.RegularInverseLift
import CombUnipotent.LeviExtension.RegularVectorRestriction
import CombUnipotent.LeviExtension.GeometricConjugationRegular
import CombUnipotent.LeviExtension.RegularPost

/-! # The inverse parameter gives the inverse linear equivalence -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open scoped TensorProduct
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] {Q : ClassicalSpace V} {E : Submodule ℂ V}
    {s : Cover G Q} {H : Subgroup G}


/-- The inverse parameter gives the inverse linear equivalence. -/
theorem levi_middle_action_inverse
    (r : H → (middle Q E ≃ₗ[ℂ] middle Q E))
    (hr : ∀ h : H, ∀ x : middle Q E, ((r h) x : V) = s.rep h.val x) :
    ∀ h : H, r h⁻¹ = (r h).symm := by
  intro h
  apply LinearEquiv.ext
  intro x
  apply (r h).injective
  apply Subtype.ext
  rw [hr h (r (h⁻¹) x), LinearEquiv.apply_symm_apply, hr (h⁻¹) x]
  calc
    s.rep h.val (s.rep (h⁻¹).val (x : V)) =
        s.rep (h.val * (h⁻¹).val) (x : V) := by
      have hm := (s.rep.map_mul h.val (h⁻¹).val).symm
      have hm' := congrArg (fun f => f (x : V)) hm
      simpa using hm'
    _ = (x : V) := by
      have hv : (h⁻¹ : H).val = h.val⁻¹ := by rfl
      rw [hv]
      simp

end BMSZ.Theory.LeviExtension.CompactBase

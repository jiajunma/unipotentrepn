import CombUnipotent.LeviExtension.WittMiddleConjugate
import CombUnipotent.LeviExtension.MiddleLiftSection
import CombUnipotent.LeviExtension.WittMiddleRestriction
import CombUnipotent.LeviExtension.RegularInverseLift
import CombUnipotent.LeviExtension.RegularVectorRestriction
import CombUnipotent.LeviExtension.GeometricConjugationRegular
import CombUnipotent.LeviExtension.RegularPost

/-! # Middle conjugation commutes with lifting and compression -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open scoped TensorProduct
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] {Q : ClassicalSpace V} {E : Submodule ℂ V}
    {s : Cover G Q} {H : Subgroup G}


/-- Middle conjugation commutes with lifting and compression. -/
theorem levi_middle_conjugation (hE : Isotropic Q E) (hl : H ≤ levi s E)
    (r : H → (middle Q E ≃ₗ[ℂ] middle Q E))
    (hr : ∀ h : H, ∀ x : middle Q E, ((r h) x : V) = s.rep h.val x) :
    ∀ (h : H) (y : End ℂ (middle Q E)),
      middleLiftCompression hE ((s.rep h.val).conj.toLinearMap (middleLift hE y)) =
        (r h).conj.toLinearMap y := by
  intro h y
  exact (congrArg (middleLiftCompression hE) (witt_middle_conjugate hE (s.rep h.val) (s.compact _) (hl h.property) (r h) (hr h) y)).trans (middle_lift_section hE ((r h).conj y))

end BMSZ.Theory.LeviExtension.CompactBase

import CombUnipotent.LeviExtension.CovariantTranslate

/-! # Opposite changes of frame cancel on regular covariants -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective

variable {V G U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [AddCommGroup U] [Module ℂ U]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {s : Cover G Q} {H : Subgroup G}

/-- Opposite changes of frame cancel on regular covariants. -/
theorem regular_translate_inverse (hs : ClassicalCover s) (hl : H ≤ levi s E)
    (D : H → End ℂ U) (g : G) (x : covariantModule hE hl D) :
    covariantTranslate hE hs hl D g (covariantTranslate hE hs hl D g⁻¹ x) = x := by
  apply Subtype.ext
  funext k
  change x.val (g⁻¹ * (g * k)) = x.val k
  rw [inv_mul_cancel_left]

end BMSZ.Theory.LeviExtension.CompactBase

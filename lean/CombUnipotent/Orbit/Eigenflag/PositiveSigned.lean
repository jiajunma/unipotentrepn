import CombUnipotent.Orbit.Eigenflag.SignedSeries

/-! # The sign change on the positive slice -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open MvPowerSeries

/-- Restriction kills the differences with the signed action. -/
theorem positive_restriction_signed (α β : Type) [Finite α] [Finite β] :
  (positive_restriction α β).comp (signed_series α β) = positive_restriction α β := by
  haveI : IsAdicComplete (RingHom.ker (origin (Option α) ℂ).toRingHom)
      (MvPowerSeries (Option α) ℂ) := origin_complete
  apply series_agreement (origin (Option α) ℂ)
  rintro (_|(_|_)) <;>
    simp only [AlgHom.comp_apply, signed_series_X, map_neg, positive_restriction_X, neg_zero]

end BMSZ.Orbit.Eigenflag

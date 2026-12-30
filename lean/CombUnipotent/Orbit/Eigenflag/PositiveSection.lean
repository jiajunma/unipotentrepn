import CombUnipotent.Orbit.Eigenflag.SignedSeries

/-! # The positive-coordinate section -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open MvPowerSeries

/-- Restriction is split by the series in the retained coordinates. -/
theorem positive_restriction_section (α β : Type) [Finite α] [Finite β] :
  Function.LeftInverse (positive_restriction α β) (positive_section α β) := by
  intro x
  exact fixed_series (u := (positive_restriction α β).comp (positive_section α β)) (by
    intro i
    cases i with
    | none =>
      simp only [AlgHom.comp_apply, positive_section_X, Option.map, positive_restriction_X]
    | some i =>
      simp only [AlgHom.comp_apply, positive_section_X, Option.map, positive_restriction_X]) x

end BMSZ.Orbit.Eigenflag

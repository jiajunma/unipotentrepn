import CombUnipotent.Orbit.Eigenflag.SignedSeries

/-! # The sign change on a power series ring -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open MvPowerSeries

/-- Negating every negative coordinate twice fixes the complete ring. -/
theorem signed_series_sq (α β : Type) [Finite α] [Finite β] :
  Function.Involutive (signed_series α β) := by
  intro x
  have hu : ∀ t, ((signed_series α β).comp (signed_series α β)) (X t) = X t := by
    intro t
    cases t with
    | none => simp only [AlgHom.comp_apply, signed_series_X]
    | some s =>
      cases s with
      | inl i => simp only [AlgHom.comp_apply, signed_series_X]
      | inr j => simp only [AlgHom.comp_apply, signed_series_X, map_neg, neg_neg]
  exact fixed_series (u := (signed_series α β).comp (signed_series α β)) hu x

end BMSZ.Orbit.Eigenflag

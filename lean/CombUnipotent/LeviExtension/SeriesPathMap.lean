import CombUnipotent.Orbit.Eigenflag.SeriesPoint
import CombUnipotent.Orbit.Eigenflag.SeriesTangent
import CombUnipotent.Orbit.Eigenflag.SeriesCoordinates
import CombUnipotent.Orbit.Eigenflag.OrbitAxes

/-! # Construct the substitution from its values on the variables -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPowerSeries
open scoped TensorProduct

variable {α : Type} [Finite α]
    (W : α → MvPowerSeries (Option α) ℂ)
    (f : MvPowerSeries (Option α) ℂ →ₐ[ℂ] MvPowerSeries (Option α) ℂ)

/-- Construct the substitution from its values on the variables. -/
theorem series_path_map (h0 : ∀ i, constantCoeff (W i) = 0) : ∃ f : MvPowerSeries (Option α) ℂ →ₐ[ℂ] MvPowerSeries (Option α) ℂ, f (X none) = X none ∧ ∀ i, f (X (some i)) = W i := by
  let z : Option α → MvPowerSeries (Option α) ℂ := fun j => j.elim (X none) W
  have hz : ∀ j : Option α, constantCoeff (z j) = 0 := by
    intro j
    cases j with
    | none => simp [z]
    | some i => simpa [z] using h0 i
  refine ⟨centered_subst z hz, ?_, ?_⟩
  · change centered_subst z hz (X none) = X none
    rw [centered_subst_X]
    rfl
  · intro i
    change centered_subst z hz (X (some i)) = W i
    rw [centered_subst_X]
    rfl

end BMSZ.Theory.LeviExtension.Effective

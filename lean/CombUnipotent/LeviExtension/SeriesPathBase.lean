import CombUnipotent.Orbit.Eigenflag.SeriesPoint
import CombUnipotent.Orbit.Eigenflag.SeriesTangent
import CombUnipotent.Orbit.Eigenflag.SeriesCoordinates
import CombUnipotent.Orbit.Eigenflag.OrbitAxes

/-! # A centered substitution gives the required algebra homomorphism -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPowerSeries
open scoped TensorProduct

variable {α : Type} [Finite α]
    (W : α → MvPowerSeries (Option α) ℂ)
    (f : MvPowerSeries (Option α) ℂ →ₐ[ℂ] MvPowerSeries (Option α) ℂ)
variable (e : MvPowerSeries (Option α) ℂ ≃ₐ[ℂ] MvPowerSeries (Option α) ℂ)
    (r : MvPowerSeries (Option α) ℂ →ₐ[ℂ] MvPowerSeries Unit ℂ)

/-- A centered substitution gives the required algebra homomorphism. -/
theorem series_path_base {α : Type} [Finite α] :
    ∃ r : MvPowerSeries (Option α) ℂ →ₐ[ℂ] MvPowerSeries Unit ℂ,
      r (X none) = X () ∧ ∀ i : α, r (X (some i)) = 0 := by
  let z : Option α → MvPowerSeries Unit ℂ := fun j =>
    match j with
    | none => X ()
    | some _ => 0
  have hz : ∀ j : Option α, constantCoeff (z j) = 0 := by
    intro j
    cases j with
    | none => simp [z]
    | some i => simp [z]
  let ρ := centered_subst z hz
  refine ⟨ρ, ?_, ?_⟩
  · change centered_subst z hz (X none) = X ()
    rw [centered_subst_X] <;> rfl
  · intro i
    change centered_subst z hz (X (some i)) = 0
    rw [centered_subst_X] <;> rfl

end BMSZ.Theory.LeviExtension.Effective

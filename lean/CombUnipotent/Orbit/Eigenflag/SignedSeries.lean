import CombUnipotent.Orbit.Eigenflag.SeriesPoint
import CombUnipotent.Orbit.Eigenflag.FixedSeries
import CombUnipotent.Orbit.Eigenflag.SeriesAgreement
import CombUnipotent.Orbit.Eigenflag.FormalEquations
import CombUnipotent.Orbit.Eigenflag.DifferenceIdeal

/-! # The signed action and the positive coordinate section on a formal branch -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open MvPowerSeries

variable (α β : Type) [Finite α] [Finite β]

/-- Negate only the negative coordinates of a branch. The line
parameter is indexed by none. -/
def signed_series : MvPowerSeries (Option (α ⊕ β)) ℂ →ₐ[ℂ]
    MvPowerSeries (Option (α ⊕ β)) ℂ :=
  centered_subst (fun t ↦ match t with
    | none => X none
    | some (.inl i) => X (some (.inl i))
    | some (.inr j) => -X (some (.inr j))) (by
      rintro (_|(_|_)) <;> simp)

theorem signed_series_X (t : Option (α ⊕ β)) :
    signed_series α β (X t) = match t with
      | none => X none
      | some (.inl i) => X (some (.inl i))
      | some (.inr j) => -X (some (.inr j)) := by
  unfold signed_series
  rw [centered_subst_X]

/-- Set the negative coordinates equal to zero. -/
def positive_restriction : MvPowerSeries (Option (α ⊕ β)) ℂ →ₐ[ℂ]
    MvPowerSeries (Option α) ℂ :=
  centered_subst (fun t ↦ match t with
    | none => X none
    | some (.inl i) => X (some i)
    | some (.inr _) => 0) (by
      rintro (_|(_|_)) <;> simp)

theorem positive_restriction_X (t : Option (α ⊕ β)) :
    positive_restriction α β (X t) = match t with
      | none => X none
      | some (.inl i) => X (some i)
      | some (.inr _) => 0 := by
  unfold positive_restriction
  rw [centered_subst_X]

/-- Include the power series in the scalar and positive coordinates. -/
def positive_section : MvPowerSeries (Option α) ℂ →ₐ[ℂ]
    MvPowerSeries (Option (α ⊕ β)) ℂ :=
  centered_subst (fun i ↦ X (i.map Sum.inl)) (fun _ ↦ constantCoeff_X _)

omit [Finite β] in
theorem positive_section_X (i : Option α) :
    positive_section α β (X i) = X (i.map Sum.inl) :=
  centered_subst_X _ _

omit [Finite α] [Finite β] in
/-- The variables for the negative orbit directions. -/
def negative_variables : Set (MvPowerSeries (Option (α ⊕ β)) ℂ) :=
  Set.range fun j : β ↦ X (some (.inr j))

end BMSZ.Orbit.Eigenflag

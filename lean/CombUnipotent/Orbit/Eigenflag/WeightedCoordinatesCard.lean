import CombUnipotent.Orbit.Eigenflag.GraphProductLength
import Mathlib.Data.Fintype.BigOperators

/-! # Counting the coordinates of free modules on a finite family -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
variable {R D M ι : Type} [CommRing R] [CommRing D] [AddCommGroup M] [Module R M]

/-- A branch of rank zero contributes no coordinates. -/
theorem weighted_coordinates_card [Fintype ι] (d : ι → ℕ) :
  Nat.card (Σ i, Fin (d i)) = ∑ i, d i := by
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp

end BMSZ.Orbit.Eigenflag

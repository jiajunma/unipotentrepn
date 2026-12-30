import CombUnipotent.Orbit.Eigenflag.GraphProductLength
import Mathlib.Data.Fintype.BigOperators

/-! # Counting coordinates of constant rank on a finite family -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
variable {R D M ι : Type} [CommRing R] [CommRing D] [AddCommGroup M] [Module R M]

/-- With constant rank the total number of coordinates is the product. -/
theorem constant_coordinates_card [Finite ι] (d : ℕ) :
  Nat.card (ι × Fin d) = Nat.card ι * d := by
  rw [Nat.card_prod, Nat.card_fin]

end BMSZ.Orbit.Eigenflag

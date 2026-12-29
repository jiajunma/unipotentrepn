import CombUnipotent.CountingProof.NeutralParity

/-! # The dimension of a product of even strings
-/

noncomputable section

namespace BMSZ.Counting.Neutral
open Module

open BMSZ.Orbit
open scoped Classical

theorem even_rows_size (xs : DualPart) :
  2 ∣ finrank ℂ ((j : {i : Fin xs.length // xs.get i % 2 = 0}) → Fin (xs.get j.val) → ℂ) := by
  rw [Module.finrank_pi_fintype]
  apply Finset.dvd_sum
  intro j hj
  rw [Module.finrank_pi, Fintype.card_fin]
  exact Nat.dvd_of_mod_eq_zero j.property

end BMSZ.Counting.Neutral

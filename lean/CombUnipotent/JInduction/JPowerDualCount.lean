import CombUnipotent.Annihilator.CorootComparison
import CombUnipotent.Annihilator.CartanPolynomial
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RepresentationTheory.Character
import CombUnipotent.JInduction.Passage

noncomputable section

namespace BMSZ.Counting.JInduction

open Module Representation
open scoped Classical

variable {G X Y : Type} [Group G] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y]

/-- Inversion symmetry of the target trace equates the multiplicities of dual source types. -/
theorem symmetric_dual_count [Fintype G] [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y] (U : Representation ℂ G X) (A : Representation ℂ G Y) (ha : ∀ g, A.character g⁻¹ = A.character g) :
    finrank ℂ (U.dual.IntertwiningMap A) = finrank ℂ (U.IntertwiningMap A) := by
  letI : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (OAI.Saxl.complex_card_ne_zero G)
  apply Nat.cast_injective (R := ℂ)
  rw [← card_inv_mul_sum_char_mul_char_eq_finrank, ← card_inv_mul_sum_char_mul_char_eq_finrank]
  congr 1
  apply Fintype.sum_equiv (_root_.Equiv.inv G) _ _
  intro g
  simp only [_root_.Equiv.inv_apply, char_dual, inv_inv, ha g]

end BMSZ.Counting.JInduction

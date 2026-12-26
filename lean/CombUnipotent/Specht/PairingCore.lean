import CombUnipotent.Specht.SignedBranch
import CombUnipotent.Specht.StripMultiplicity
import CombUnipotent.CountingProof.AWeights

/-! # The two central factors of type A in (7.10) and (7.14) -/

noncomputable section

namespace BMSZ.Counting.Matching
open Pieri
open OAI.Saxl Finset
open scoped Classical
variable {P Q R S : YoungDiagram} {a b n : ℕ}

open Paired SignedPerm

def letters (t : ℕ) : Doubled (Fin t) ≃ Fin (2*t) :=
  Fintype.equivOfCardEq (by simp [Doubled,mul_comm])

/-- No parity restriction on the input. Odd sizes have no matching summand. -/
def coreDim (b : Bool) (P : YoungDiagram) : ℕ :=
  if h : P.card = 2 * (P.card/2) then
    inducedMultiplicity (inclusion (letters (P.card/2))) (if b then parity else 1)
      (spechtRep (canonicalTableau P h))
  else 0

theorem even_size (h : EvenRows P) : P.card = 2 * (P.card/2) := by
  have he : 2 ∣ P.card := by
    rw [TypeA.card_rows P le_rfl]
    exact Finset.dvd_sum fun i _ ↦ Nat.dvd_of_mod_eq_zero (h i)
  exact (Nat.mul_div_cancel' he).symm

theorem core_rows (P : YoungDiagram) :
    coreDim false P = if EvenRows P then 1 else 0 := by
  unfold coreDim
  split
  · exact signed_branching _ false _
  · next h => exact (ite_eq_right (mt even_size h)).symm

theorem core_cols (P : YoungDiagram) :
    coreDim true P = if ∀ j, P.colLen j % 2 = 0 then 1 else 0 := by
  unfold coreDim
  split
  · exact signed_branching _ true _
  · next h =>
    apply Eq.symm
    apply ite_eq_right
    intro he
    have hs : EvenRows P.transpose := by simpa [EvenRows] using he
    exact h (by simpa using even_size hs)

theorem core_transpose (P : YoungDiagram) : coreDim false P = coreDim true P.transpose := by
  rw [core_rows,core_cols]
  exact if_congr (by simp [EvenRows]) rfl rfl

theorem core_quaternionic (P : YoungDiagram) : coreDim true P = Nat.card (TypeA.AH P) := by
  rw [core_cols,TypeA.card_quaternionic]

end BMSZ.Counting.Matching

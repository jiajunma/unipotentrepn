import CombUnipotent.Cartans.RealParameterBDelta
import CombUnipotent.Cartans.QuatGeometric

/-! # The connected quaternionic Cartans and Definition 4.2 -/

noncomputable section

namespace BMSZ.Counting.CartanQ.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open CartanB RealTorus Sum
variable {t s r : ℕ} {B G : Type}

abbrev I (t s r : ℕ) := CartanB.Langlands.Axis t s r (Fin 0)
abbrev Roots (t s r : ℕ) := CartanB.Langlands.ChoiceOfRoots t s r (Fin 0)

/-- Doubled imaginary shift in the sum coordinates of the original matrix torus. -/
def delta (axial : Bool) (d : Directions (Fin t) (Fin s) (Fin r)) (i : I t s r) : ℤ :=
  d.twiceDelta i + match i with
    | inl _ => 0
    | inr (inl k) => if axial then (d.short k).val else -(d.short k).val
    | inr (inr a) => Fin.elim0 a

variable (axial : Bool) (e : B ⊕ G ≃ I t s r) (d : Roots t s r) (q : SignedPerm (I t s r))

def baseWeight :=
  Directions.twiceWeight (fun i ↦ !residue e q i) (unitSign q) 0 + delta axial (d q)

theorem compact_delta (k : Fin s ⊕ Fin r) :
    Even (delta axial (d q) (inr (inl k))) := by
  rw [delta,Int.even_add]
  refine iff_of_false ((d q).compact_odd _ _) ?_
  rcases Int.units_eq_one_or ((d q).short k) with h|h <;> cases axial <;> norm_num [h]

theorem weight_parity (i : I t s r) :
    Even (baseWeight axial e d q i) ↔
      (residue e q i = true ↔ Even (delta axial (d q) i)) := by
  rw [baseWeight,Pi.add_apply,Int.even_add]
  refine iff_congr ?_ Iff.rfl
  dsimp only [Directions.twiceWeight]
  rcases Int.units_eq_one_or (unitSign q i) with h|h <;> rcases Bool.eq_false_or_eq_true (residue e q i) with h'|h' <;> norm_num [h,h']

theorem admissible :
    Periodic (baseWeight axial e d q) ↔ Directions.Colors (residue e q) := by
  rw [CartanB.Langlands.periods,Directions.Periods,Directions.Colors]
  apply and_congr
  · apply forall_congr'
    intro j
    rw [Int.even_add,weight_parity,weight_parity]
    have he : delta axial (d q) (inl (j,true)) =
        delta axial (d q) (inl (j,false)) := rfl
    rw [he]
    cases residue e q (inl (j,false)) <;> cases residue e q (inl (j,true)) <;>
      simp only [Bool.false_eq_true] <;> tauto
  · apply forall_congr'
    intro k
    rw [weight_parity,iff_true_intro (compact_delta axial d q k),iff_true]

end BMSZ.Counting.CartanQ.Langlands

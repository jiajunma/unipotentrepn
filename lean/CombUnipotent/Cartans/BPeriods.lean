import CombUnipotent.Cartans.BRoots
import CombUnipotent.Cartans.BTranslation

/-! # The rank-one circle conditions from the imaginary shift in Counting (4.2) -/

noncomputable section

namespace BMSZ.Counting.CartanB
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical

open Sum

variable {T A S R B G : Type}

/-- Signs of the positive imaginary roots in (4.2), read one coordinate at
a time. For each pair of compact axes take the coefficients in both long
roots. We allow independent choices, since the parity is independent of
the positive system. The final fields subtract the integral compact sum. -/
structure Directions (T S R : Type) where
  pair : T → ℤˣ
  short : S ⊕ R → ℤˣ
  plus : (S ⊕ R) → (S ⊕ R) → ℤˣ
  minus : (S ⊕ R) → (S ⊕ R) → ℤˣ
  compactPair : T → ℤ
  compact : S ⊕ R → ℤ

namespace Directions

variable [Fintype S] [Fintype R] (d : Directions T S R)

/-- Twice the imaginary shift on each coordinate. -/
def twiceDelta : Axes T A S R → ℤ
  | .inl p => (d.pair p.1).val - 2 * d.compactPair p.1
  | .inr (.inl k) => (d.short k).val +
      (∑ j ∈ univ.erase k, ((d.plus k j).val + (d.minus k j).val)) - 2 * d.compact k
  | .inr (.inr _) => 0

theorem split_zero (a : A) : d.twiceDelta (inr (inr a)) = 0 := rfl

theorem complex_even (A : Type) (t : T) :
    Even (d.twiceDelta (A := A) (inl (t,false)) + d.twiceDelta (A := A) (inl (t,true))) :=
  ⟨(d.pair t).val - 2 * d.compactPair t,rfl⟩

private theorem unit_odd (x : ℤˣ) : ¬ Even x.val := by
  rcases Int.units_eq_one_or x with rfl|rfl <;> norm_num

theorem compact_odd (A : Type) (k : S ⊕ R) :
    ¬ Even (d.twiceDelta (A := A) (inr (inl k))) := by
  have hl : Even (∑ j ∈ univ.erase k, ((d.plus k j).val + (d.minus k j).val)) :=
    even_sum _ fun i _ ↦ Int.even_add.mpr (iff_of_false (unit_odd _) (unit_odd _))
  rw [twiceDelta,Int.even_sub,Int.even_add]
  intro he
  exact unit_odd _ ((he.mpr (even_two_mul _)).mpr hl)

/-- Periods on the circles in the complex and compact Cartan factors. -/
def Periods (ν : Axes T A S R → ℤ) : Prop :=
  (∀ t, Even (ν (inl (t,false)) + ν (inl (t,true)))) ∧
  ∀ k, Even (ν (inr (inl k)))

def Colors (m : Axes T A S R → Bool) : Prop :=
  (∀ t, m (inl (t,false)) = m (inl (t,true))) ∧
  ∀ k, m (inr (inl k)) = true

/-- A doubled weight in any signed frame and translated by an arbitrary
integral character. -/
def twiceWeight (m : Axes T A S R → Bool) (z : Axes T A S R → ℤˣ)
    (n : Axes T A S R → ℤ) (i : Axes T A S R) : ℤ :=
  (if m i then (z i).val else 0) + 2 * n i

theorem periods_iff (m : Axes T A S R → Bool) (z : Axes T A S R → ℤˣ)
    (n : Axes T A S R → ℤ) :
    Periods (twiceWeight m z n + d.twiceDelta) ↔ Colors m := by
  have hv (i : Axes T A S R) : Even (twiceWeight m z n i) ↔ m i = false := by
    unfold twiceWeight
    rw [Int.even_add]
    cases m i <;> simp [unit_odd]
  unfold Periods Colors
  apply and_congr
  · apply forall_congr'
    intro t
    simp only [Pi.add_apply]
    rw [add_add_add_comm,Int.even_add,iff_true_intro (d.complex_even A t),iff_true,
      Int.even_add,hv,hv]
    cases m (inl (t,false)) <;> cases m (inl (t,true)) <;> simp
  · apply forall_congr'
    intro k
    simp only [Pi.add_apply,Int.even_add,hv,iff_false_intro (d.compact_odd A k)]
    cases m (inr (inl k)) <;> simp

end Directions

end BMSZ.Counting.CartanB

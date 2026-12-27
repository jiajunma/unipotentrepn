import CombUnipotent.Cartans.EvenDirections
import CombUnipotent.CountingProof.CartanCharacter

/-! # Circle periods on the two quaternionic Cartans -/

noncomputable section

namespace BMSZ.Counting.CartanQ
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB CartanSp
open scoped Classical

open Sum
variable {T K B G : Type}

/-- Complex pairs are now in the coordinates where the imaginary root is a difference. -/
abbrev Axis (T K : Type) := Doubled T ⊕ K

def Good (v : Axis T K → Bool) : Prop :=
  (∀ i, v (inl (i,false)) = v (inl (i,true))) ∧ ∀ j, v (inr j) = true

def weight (v : Axis T K → Bool) (z : Axis T K → ℤˣ) (n : Axis T K → ℤ) (i : Axis T K) : ℤ :=
  (if v i then 0 else (z i).val) + 2 * n i

theorem weight_even (v : Axis T K → Bool) (z : Axis T K → ℤˣ) (n : Axis T K → ℤ)
    (i : Axis T K) : Even (weight v z n i) ↔ v i = true := by
  rw [weight,Int.even_add]
  rcases Int.units_eq_one_or (z i) with h|h <;> cases v i <;> norm_num [h]

variable [Fintype K]

/-- The flag is true for the symplectic group and false for the orthogonal one.
Twice the shift changes sign on the second coordinate of each complex pair. -/
def shift (axial : Bool) (d : Directions T K (Fin 0)) : Axis T K → ℤ
  | .inl (i,b) =>
    let x := (d.pair i).val - 2 * d.compactPair i
    if b then -x else x
  | .inr j =>
    d.twiceDelta (A := Fin 0) (inr (inl (inl j))) +
      if axial then (d.short (inl j)).val else -(d.short (inl j)).val

theorem compact_even (axial : Bool) (d : Directions T K (Fin 0)) (j : K) :
    Even (shift axial d (inr j)) := by
  rw [shift,Int.even_add]
  refine iff_of_false (d.compact_odd (Fin 0) (inl j)) ?_
  rcases Int.units_eq_one_or (d.short (inl j)) with h|h <;> cases axial <;> norm_num [h]

theorem pair_even (axial : Bool) (d : Directions T K (Fin 0)) (i : T) :
    Even (shift axial d (inl (i,false)) - shift axial d (inl (i,true))) := by
  simp only [shift,Bool.false_eq_true,↓reduceIte,sub_neg_eq_add]
  exact Even.add_self _

variable [Fintype T]

def Circles (v : Axis T K → ℤ) : Prop :=
  ∀ (a : T → ℤ) (b : K → ℤ),
    Even ((∑ i, a i * (v (inl (i,false)) - v (inl (i,true)))) +
      ∑ j, b j * v (inr j))

theorem generators (v : Axis T K → ℤ) : Circles v ↔
    (∀ i, Even (v (inl (i,false)) - v (inl (i,true)))) ∧ ∀ j, Even (v (inr j)) := by
  constructor
  · intro h
    constructor
    · intro i
      simpa [ite_mul] using h (fun j ↦ if j = i then 1 else 0) 0
    · intro i
      simpa [ite_mul] using h 0 (fun j ↦ if j = i then 1 else 0)
  · rintro ⟨hp,hc⟩ a b
    exact (even_sum _ (fun i _ ↦ (hp i).mul_left _)).add
      (even_sum _ (fun j _ ↦ (hc j).mul_left _))

theorem periods (axial : Bool) (d : Directions T K (Fin 0)) (v : Axis T K → Bool)
    (z : Axis T K → ℤˣ) (n : Axis T K → ℤ) :
    Circles (weight v z n + shift axial d) ↔ Good v := by
  rw [generators,Good]
  apply and_congr
  · apply forall_congr'
    intro i
    simp only [Pi.add_apply]
    rw [add_sub_add_comm,Int.even_add,iff_true_intro (pair_even axial d i),iff_true,
      Int.even_sub,weight_even,weight_even]
    cases v (inl (i,false)) <;> cases v (inl (i,true)) <;> simp
  · apply forall_congr'
    intro j
    rw [Pi.add_apply,Int.even_add,iff_true_intro (compact_even axial d j),iff_true,weight_even]

end BMSZ.Counting.CartanQ

import CombUnipotent.Cartans.SpLift
import CombUnipotent.Cartans.BPeriods

/-! # Circle periods on the real symplectic Cartan and its metaplectic cover -/

noncomputable section

namespace BMSZ.Counting.CartanSp
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB
open scoped Classical

open Sum CartanB.RootTest

/-- The last block is empty. All compact planes form one block. -/
abbrev Space (T A : Type) (k : ℕ) := Axes T A (Fin k) (Fin 0)

variable {T A : Type} {k : ℕ}

def compactAxis (i : Fin k) : Space T A k := inr (inl (inl i))

/-- For type C the axial roots are twice the coordinates. The same
involution therefore gives the same real and imaginary support tests. -/
theorem double_axis (i : Space T A k) (h : ℂ) :
    (∀ a : Space T A k → ℂ, 2*((RootTest.conjugation T A _ _).ε i *
      a ((RootTest.conjugation T A _ _).π i)) = h * (2 * a i)) ↔
      Short (RootTest.conjugation T A _ _) h i := by
  unfold Short
  apply forall_congr'
  intro a
  rw [mul_left_comm h,mul_right_inj' (show (2:ℂ) ≠ 0 by norm_num)]

/-- The only change to twice (4.2) is the extra unit in each compact
axial root. The compact sum being subtracted is still an integral sum. -/
def delta (d : Directions T (Fin k) (Fin 0)) (i : Space T A k) : ℤ :=
  d.twiceDelta i + match i with
    | .inr (.inl j) => (d.short j).val
    | _ => 0

theorem delta_compact (d : Directions T (Fin k) (Fin 0)) (A : Type) (i : Fin k) :
    Even (delta d (compactAxis (A := A) i)) := by
  have h := d.compact_odd A (inl i)
  have hv : ¬ Even (d.short (inl i)).val := by
    rcases Int.units_eq_one_or (d.short (inl i)) with h|h <;> norm_num [h]
  exact Int.even_add.mpr (iff_of_false h hv)

theorem delta_split (d : Directions T (Fin k) (Fin 0)) (i : A) :
    delta d (inr (inr i)) = 0 := rfl

theorem delta_pair (d : Directions T (Fin k) (Fin 0)) (A : Type) (t : T) :
    Even (delta d (A := A) (inl (t,false)) + delta d (A := A) (inl (t,true))) := by
  simpa [delta] using d.complex_even A t

/-- A full turn of a compact plane has determinant winding one, whereas
a turn on a complex pair has determinant winding zero. The flag m is true
for a genuine character. -/
def Periods [Fintype T] (m : Bool) (v : Space T A k → ℤ) :=
  ∀ (p : T → ℤ) (c : Fin k → ℤ),
    Even ((∑ i, p i * (v (inl (i,false)) + v (inl (i,true)))) +
      ∑ j, c j * (v (compactAxis j) - m.toNat))

theorem generator_periods [Fintype T] (m : Bool) (v : Space T A k → ℤ) :
    Periods m v ↔ (∀ i, Even (v (inl (i,false)) + v (inl (i,true)))) ∧
      ∀ j, Even (v (compactAxis j) - m.toNat) := by
  constructor
  · intro h
    constructor
    · intro i
      simpa [ite_mul] using h (fun j ↦ if j = i then 1 else 0) 0
    · intro i
      simpa [ite_mul] using h 0 (fun j ↦ if j = i then 1 else 0)
  · rintro ⟨hp,hc⟩ p c
    exact (even_sum _ (fun i _ ↦ (hp i).mul_left _)).add
      (even_sum _ (fun j _ ↦ (hc j).mul_left _))

def Admissible (m : Bool) (x : Space T A k → Bool) : Prop :=
  (∀ i, x (inl (i,false)) = x (inl (i,true))) ∧ ∀ j, x (compactAxis j) = m

theorem periods_iff [Fintype T] (m : Bool) (x : Space T A k → Bool)
    (d : Directions T (Fin k) (Fin 0)) (z : Space T A k → ℤˣ) (n : Space T A k → ℤ) :
    Periods m (Directions.twiceWeight x z n + delta d) ↔ Admissible m x := by
  have hv (i : Space T A k) : Even (Directions.twiceWeight x z n i) ↔ x i = false := by
    unfold Directions.twiceWeight
    rw [Int.even_add]
    rcases Int.units_eq_one_or (z i) with h|h <;> cases x i <;> norm_num [h]
  rw [generator_periods,Admissible]
  apply and_congr
  · apply forall_congr'
    intro i
    simp only [Pi.add_apply]
    rw [add_add_add_comm,Int.even_add,iff_true_intro (delta_pair d A i),iff_true,
      Int.even_add,hv,hv]
    cases x (inl (i,false)) <;> cases x (inl (i,true)) <;> simp
  · apply forall_congr'
    intro j
    rw [Pi.add_apply,Int.even_sub,Int.even_add,hv,iff_true_intro (delta_compact d A j),iff_true]
    cases x (compactAxis j) <;> cases m <;> norm_num

end BMSZ.Counting.CartanSp

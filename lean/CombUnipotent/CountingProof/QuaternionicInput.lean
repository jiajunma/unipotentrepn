import CombUnipotent.CountingProof.Quaternionic
import CombUnipotent.MYD.Quasi
import CombUnipotent.Orbit.SignedRecognition

/-!
# Quaternionic column data from a good-parity dual orbit

The same functions compute the painting heights and the column test
for the Barbasch–Vogan dual. A balanced pair gives two odd columns
and is retained until the signed row conditions are imposed.
-/

namespace Quaternionic

open DualPart
open BMSZ.Orbit (SYD)

variable {n : ℕ} {a b : Fin n → ℕ} {m x y : ℕ} {dp xs : DualPart}

/-- The two column lists have a common length including the padded zero. -/
structure Heights where
  n : ℕ
  a : Fin n → ℕ
  b : Fin n → ℕ

def empty : Heights := ⟨0,Fin.elim0,Fin.elim0⟩

def Heights.cons (x y : ℕ) (p : Heights) : Heights :=
  ⟨p.n+1,Fin.cons (α := fun _ ↦ ℕ) x p.a,Fin.cons (α := fun _ ↦ ℕ) y p.b⟩

/-- Pair the C* rows, including the last unpaired row. -/
def heights : DualPart → Heights
  | [] => empty
  | [x] => Heights.cons 0 (x/2) empty
  | x :: y :: dp => Heights.cons ((y+1)/2) (x/2) (heights dp)

def leading (dp : DualPart) : ℕ := (dp.headD 0 + 1)/2

/-- Test the columns, allowing implicit zeros at the end. -/
def Columns : {n : ℕ} → (Fin n → ℕ) → (Fin n → ℕ) → DualPart → Prop
  | 0, _, _, xs => ∀ i, xs.getD i 0 = 0
  | _+1, a, b, xs =>
    BMSZ.Orbit.first xs = (if a 0 ≤ b 0 then 2*b 0 else 2*b 0+1) ∧
    BMSZ.Orbit.second xs = (if a 0 ≤ b 0 then 2*a 0 else 2*b 0+1) ∧
    Columns (drop a) (drop b) xs.tail.tail

structure CInput (p : Heights) (xs : DualPart) : Prop where
  ordered : Ordered p.a p.b
  separated : Separated p.a p.b
  cols : Columns p.a p.b xs

structure DInput (m : ℕ) (p : Heights) (xs : DualPart) : Prop where
  tail : CInput p xs.tail
  head : BMSZ.Orbit.first xs = 2*m
  left : ∀ i, p.b i ≤ leftD m p.a i

theorem cons_input {p : Heights} (h : CInput p xs.tail.tail)
    (ho : x ≤ y+1) (hs : ∀ i, p.b i ≤ x)
    (h₁ : BMSZ.Orbit.first xs = if x ≤ y then 2*y else 2*y+1)
    (h₂ : BMSZ.Orbit.second xs = if x ≤ y then 2*x else 2*y+1) :
    CInput (Heights.cons x y p) xs := by
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => exact ho
    | succ i => exact h.ordered i
  · intro i j hij
    cases j using Fin.cases with
    | zero => exact (Nat.not_lt_zero i.val hij).elim
    | succ j =>
      cases i using Fin.cases with
      | zero => exact hs j
      | succ i => exact h.separated _ _ (Fin.succ_lt_succ_iff.mp hij)
  · exact ⟨h₁,h₂,h.cols⟩

theorem empty_input : CInput empty [] :=
  ⟨fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i,fun i ↦ by simp⟩

theorem right_bound (h : OrbitInput dp .C) (hb : ∀ t ∈ dp, t ≤ y) :
    ∀ i, (heights dp).b i ≤ y/2 := by
  induction dp using List.twoStepInduction with
  | nil => intro i; exact Fin.elim0 i
  | singleton x =>
    rw [heights]
    intro i
    cases i using Fin.cases with
    | zero => exact Nat.div_le_div_right (hb x List.mem_cons_self)
    | succ i => exact Fin.elim0 i
  | cons_cons x w dp ih =>
    rw [heights]
    intro i
    cases i using Fin.cases with
    | zero => exact Nat.div_le_div_right (hb x List.mem_cons_self)
    | succ i => exact ih h.tail.tail (fun z hz ↦ hb z (by simp [hz])) i

/-- The BV columns are computed from the input, including both branches
of Definition 4.5 and the singleton [1] of zero dual size. -/
theorem input_C (h : OrbitInput dp .C) : CInput (heights dp) (bvCols dp .C) := by
  change CInput (heights dp) (bvPairs dp)
  induction dp using List.twoStepInduction with
  | nil => exact empty_input
  | singleton x =>
    have hx : x % 2 = 1 := h.head_mod
    rw [heights,bvPairs,ite_eq_right (show ¬ x % 2 = 0 by omega)]
    split
    · apply cons_input empty_input (by omega) (fun i ↦ Fin.elim0 i)
      all_goals simp
      omega
    · apply cons_input empty_input (by omega) (fun i ↦ Fin.elim0 i)
      all_goals simp
      omega
  | cons_cons x y dp ih =>
    have hx : x % 2 = 1 := h.head_mod
    have hy : y % 2 = 1 := h.tail.head_mod
    have hxy := h.head_ge
    have hb := right_bound (dp := dp) (y := y) h.tail.tail
      (List.pairwise_cons.mp h.tail.sorted.pairwise).1
    rw [heights,bvPairs]
    split <;> apply cons_input (ih h.tail.tail) (by omega) (fun i ↦ by have := hb i; omega)
    all_goals simp only [BMSZ.Orbit.first_cons,BMSZ.Orbit.second_cons]; split <;> omega

theorem Separated.with_leading (hs : Separated a b) (h : ∀ i, b i ≤ m) :
    ∀ i, b i ≤ leftD m a i := by
  cases n with
  | zero => intro i; exact Fin.elim0 i
  | succ n =>
    intro i
    cases i using Fin.cases with
    | zero => exact h 0
    | succ i =>
      change b i.succ ≤ Fin.cons (α := fun _ ↦ ℕ) m a i.castSucc.succ
      rw [Fin.cons_succ]
      exact hs _ _ Fin.castSucc_lt_succ

theorem input_D (h : OrbitInput dp .D) :
    DInput (leading dp) (heights dp.tail) (bvCols dp .D) := by
  cases dp with
  | nil => exact ⟨empty_input,rfl,fun i ↦ Fin.elim0 i⟩
  | cons x dp =>
    have ht := input_C (dp := dp) h.tail
    have hx : x % 2 = 1 := h.head_mod
    have hb := right_bound (dp := dp) (y := x) h.tail (List.pairwise_cons.mp h.sorted.pairwise).1
    refine ⟨ht,?_,ht.separated.with_leading ?_⟩
    · simp only [bvCols,BMSZ.Orbit.first_cons,leading,List.headD_cons]; omega
    · intro i
      have := hb i
      simp only [leading,List.headD_cons]; omega


theorem quasi_cons {p : Heights} :
    Quasi (Heights.cons x y p).a (Heights.cons x y p).b ↔ x ≠ y+1 ∧ Quasi p.a p.b := by
  constructor
  · intro h
    exact ⟨h ⟨0,Nat.succ_pos _⟩,fun i ↦ h i.succ⟩
  · rintro ⟨hx,h⟩ i
    cases i using Fin.cases with
    | zero => exact hx
    | succ i => exact h i

theorem quasi_shift_D (h : OrbitInput (x :: dp) .D) :
    DualPart.Quasi (x :: dp) .D ↔ DualPart.Quasi dp .C := by
  refine ⟨fun hq ↦ hq.tail h (.inl rfl),?_⟩
  intro hq k
  have h₁ := row_tail (x :: dp) (i := 2*k+1) (by omega)
  have h₂ := row_tail (x :: dp) (i := 2*k+2) (by omega)
  rw [h.regular,List.tail_cons] at h₁ h₂
  have hh := hq k
  unfold RootType.pairStart at hh ⊢
  rwa [h₁,h₂] at hh

theorem quasi_shift_C (h : OrbitInput (x :: dp) .C) :
    DualPart.Quasi (x :: dp) .C ↔ BMSZ.Orbit.first dp < x ∧ DualPart.Quasi dp .D := by
  refine ⟨fun hq ↦ ⟨hq.strict h (.inl rfl),hq.tail h (.inl rfl)⟩,?_⟩
  rintro ⟨hx,hq⟩ (_|k)
  · have h₁ : row (x::dp) 1 = x := by rw [row,h.regular]; rfl
    have h₂ : row (x::dp) 2 = BMSZ.Orbit.first dp := by rw [row,h.regular]; cases dp <;> rfl
    exact fun he ↦ (hx.ne (h₂.symm.trans (he.symm.trans h₁))).elim
  · have h₁ := row_tail (x :: dp) (i := 2*k+2) (by omega)
    have h₂ := row_tail (x :: dp) (i := 2*k+3) (by omega)
    rw [h.regular,List.tail_cons] at h₁ h₂
    have hh := hq k
    simp only [RootType.pairStart] at hh ⊢
    rw [h₁,h₂] at hh
    rwa [show 2*k.succ+1 = 2*k+3 by omega]

theorem quasi_C (h : OrbitInput dp .C) :
    Quasi (heights dp).a (heights dp).b ↔ DualPart.Quasi dp .C := by
  induction dp using List.twoStepInduction with
  | nil => have := h.length_C rfl; contradiction
  | singleton x =>
    rw [quasi_shift_C h,heights,quasi_cons]
    exact iff_of_true ⟨by omega,fun i ↦ Fin.elim0 i⟩ ⟨h.head_pos,fun k ↦ by
      rw [row,h.tail.regular]; simp⟩
  | cons_cons x y dp ih =>
    have hx : x % 2 = 1 := h.head_mod
    have hy : y % 2 = 1 := h.tail.head_mod
    have hxy := h.head_ge
    rw [quasi_shift_C h,quasi_shift_D h.tail,heights,quasi_cons,ih h.tail.tail,
      BMSZ.Orbit.first_cons]
    exact and_congr_left fun _ ↦ by omega

theorem quasi_D (h : OrbitInput dp .D) :
    Quasi (heights dp.tail).a (heights dp.tail).b ↔ DualPart.Quasi dp .D := by
  cases dp with
  | nil =>
    exact iff_of_true (fun i ↦ Fin.elim0 i) (fun k ↦ by rw [row,h.regular]; simp)
  | cons x dp =>
    rw [quasi_shift_D h,List.tail_cons]
    exact quasi_C h.tail

end Quaternionic

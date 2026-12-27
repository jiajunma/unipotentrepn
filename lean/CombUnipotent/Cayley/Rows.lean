import CombUnipotent.Cayley.ComplexHom

/-! # Column differences as finite row multiplicities with the parity of (9.10) -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

namespace JM
open Analysis
attribute [local instance 100] LieRing.ofAssociativeRing

open DualPart
variable {o : Bool} {k d : ℕ} {xs ys : DualPart} {w : ℕ → ℕ}

def tail (w : ℕ → ℕ) (n : ℕ) := w (n+1)

/-- The indices in w start at zero. The corresponding lengths are n+1. -/
def Allowed (o : Bool) (w : ℕ → ℕ) :=
  ∀ n, n % 2 = o.toNat → w n % 2 = 0

def size (k : ℕ) (w : ℕ → ℕ) := ∑ i ∈ Finset.range k, (i+1) * w i

def diagrams (o : Bool) (d : ℕ) : Set (ℕ → ℕ) :=
  {w | Allowed o w ∧ ∃ k, (∀ i ≥ k, w i = 0) ∧ size k w = d}

def Rows (xs : DualPart) (w : ℕ → ℕ) : Prop :=
  ∀ i, w i + xs.getD (i+1) 0 = xs.getD i 0

theorem allowed_cons : Allowed o w ↔ (o = false → w 0 % 2 = 0) ∧ Allowed (!o) (tail w) := by
  constructor
  · intro h
    refine ⟨fun ho ↦ h 0 (by rw [ho]; rfl),fun n hn ↦ h (n+1) ?_⟩
    cases o <;> simp at hn ⊢ <;> omega
  · rintro ⟨hz,ht⟩ (_|n) hn
    · exact hz (by cases o <;> simp_all)
    · exact ht n (by cases o <;> simp at hn ⊢ <;> omega)

theorem Rows.cons {x : ℕ} :
    Rows (x :: xs) w ↔ w 0 + first xs = x ∧ Rows xs (tail w) := by
  constructor
  · intro h
    exact ⟨h 0,fun i ↦ h (i+1)⟩
  · rintro ⟨h,hs⟩ (_|i)
    · exact h
    exact hs i

theorem Rows.stop (h : Rows xs w) (i : ℕ) (hi : xs.length ≤ i) : w i = 0 := by
  have e := h i
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
    List.getElem?_eq_none hi,Option.getD_none] at e
  omega

theorem Rows.parity (h : Rows xs w) : Parity o xs ↔ Allowed o w := by
  induction xs generalizing o w with
  | nil =>
    have hw : w = 0 := funext fun i ↦ h.stop _ (Nat.zero_le _)
    cases o <;> simp [hw,Allowed,Parity,PairParity]
  | cons x xs ih =>
    obtain ⟨rfl,ht⟩ := Rows.cons.mp h
    rw [parity_cons,ih ht,allowed_cons (o := o) (w := w),and_comm]
    exact and_congr (imp_congr_right fun _ ↦ by omega) Iff.rfl

theorem Rows.sorted (h : Rows xs w) : xs.SortedGE := by
  induction xs generalizing w with
  | nil => rw [List.sortedGE_iff_pairwise]; exact .nil
  | cons x xs ih =>
    obtain ⟨rfl,ht⟩ := Rows.cons.mp h
    exact sorted_cons.mpr ⟨Nat.le_add_left _ _,ih ht⟩

theorem Rows.first_sum (h : Rows xs w) :
    (∑ i ∈ Finset.range xs.length, w i) = first xs := by
  induction xs generalizing w with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨rfl,ht⟩ := Rows.cons.mp h
    rw [List.length_cons,Finset.sum_range_succ',first_cons,add_comm]
    exact congrArg (w 0 + ·) (ih ht)

theorem Rows.weight (h : Rows xs w) : size xs.length w = xs.sum := by
  induction xs generalizing w with
  | nil => simp [size]
  | cons x xs ih =>
    obtain ⟨rfl,ht⟩ := Rows.cons.mp h
    rw [List.length_cons,List.sum_cons,← ih ht,← ht.first_sum,size,size,Finset.sum_range_succ']
    simp only [tail,zero_add,one_mul,Nat.succ_mul,Finset.sum_add_distrib]
    omega


def columns : ℕ → (ℕ → ℕ) → DualPart
  | 0,_ => []
  | k+1,w =>
    let ys := columns k (tail w)
    (w 0 + first ys) :: ys

theorem length_columns (k : ℕ) (w : ℕ → ℕ) : (columns k w).length = k := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih => rw [columns,List.length_cons,ih]

theorem rows_columns (h : ∀ i ≥ k, w i = 0) : Rows (columns k w) w := by
  induction k generalizing w with
  | zero => intro i; simp [columns,List.getD,h i (Nat.zero_le i)]
  | succ k ih =>
    rw [columns,Rows.cons]
    exact ⟨rfl,ih fun i hi ↦ h (i+1) (Nat.succ_le_succ hi)⟩

theorem diagram_iff : w ∈ diagrams o d ↔
    ∃ xs, Partition o xs ∧ xs.sum = d ∧ Rows xs w := by
  constructor
  · rintro ⟨ha,k,hk,rfl⟩
    have hr := rows_columns hk
    exact ⟨_,⟨hr.sorted,hr.parity.mpr ha⟩,by rw [← hr.weight,length_columns],hr⟩
  · rintro ⟨xs,hx,rfl,hr⟩
    exact ⟨hr.parity.mp hx.parity,_,hr.stop,hr.weight⟩

end JM

end BMSZ.Cayley

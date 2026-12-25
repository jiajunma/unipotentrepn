import CombUnipotent.MYD.Primitive

/-!
# Barbasch–Vogan duality on good-parity partitions

The rows of the input are in decreasing order. The output of Definition 4.5
is stored by columns. C* and D* use exactly the C and D formulas here.
Both labels of B give the same partition.
-/

namespace DualPart

/-- The parity of the total size of a dual C or D input is fixed. Under
good parity this is the parity of the number of positive rows. -/
structure OrbitInput (dp : DualPart) (γ : RootType) : Prop where
  sorted : dp.SortedGE
  positive : ∀ x ∈ dp, 0 < x
  parity : GoodParity dp γ
  length_C : γ = .C → dp.length % 2 = 1
  length_D : γ = .D → dp.length % 2 = 0

variable {xs : DualPart} {x y : ℕ} {γ : RootType}

@[local simp] private theorem emptySorted : ([] : DualPart).SortedGE :=
  List.Pairwise.nil.sortedGE

theorem OrbitInput.regular (h : OrbitInput xs γ) : DualPart.regular xs = xs :=
  regular_eq h.sorted h.positive

theorem OrbitInput.row_mod (h : OrbitInput xs γ) (x : ℕ) (hx : x ∈ xs) :
    x % 2 = (oddRows γ).toNat := h.parity x hx (h.positive x hx)

theorem OrbitInput.head_pos (h : OrbitInput (x :: xs) γ) : 0 < x :=
  h.positive x List.mem_cons_self

theorem OrbitInput.head_mod (h : OrbitInput (x :: xs) γ) :
    x % 2 = (oddRows γ).toNat := h.row_mod x List.mem_cons_self

theorem OrbitInput.head_ge (h : OrbitInput (x :: y :: xs) γ) : y ≤ x :=
  (List.pairwise_cons.mp h.sorted.pairwise).1 y (by simp)

/-- The exception in (3.10) avoids a nonexistent empty type B dual orbit. -/
def orbitDescent (dp : DualPart) (γ : RootType) : DualPart :=
  match dp, γ with
  | [], .D => [1]
  | _, _ => dp.tail

theorem OrbitInput.tail (h : OrbitInput (x :: xs) γ) :
    OrbitInput xs γ.dualDescent := by
  refine ⟨h.sorted.pairwise.tail.sortedGE, fun a ha ↦ h.positive a (by simp [ha]),
    fun a ha _ ↦ ?_, ?_, ?_⟩
  · rw [h.row_mod a (by simp [ha])]
    cases γ <;> rfl
  · cases γ <;> simp [RootType.dualDescent]
    have hl := h.length_D rfl
    rw [List.length_cons] at hl
    omega
  · cases γ <;> simp [RootType.dualDescent]
    have hl := h.length_C rfl
    rw [List.length_cons] at hl
    omega

theorem OrbitInput.descent (h : OrbitInput xs γ) :
    OrbitInput (orbitDescent xs γ) γ.dualDescent := by
  cases xs with
  | cons x xs => exact h.tail
  | nil =>
    cases γ with
    | C => exact False.elim (by have := h.length_C rfl; simp at this)
    | D =>
      exact ⟨by simp [orbitDescent], by simp [orbitDescent],
        by simp [GoodParity, orbitDescent, RootType.dualDescent, oddRows],
        fun _ ↦ rfl, by simp [RootType.dualDescent]⟩
    | _ => exact ⟨by simp [orbitDescent], by simp [orbitDescent],
        by simp [GoodParity, orbitDescent], by simp [RootType.dualDescent],
        by simp [RootType.dualDescent]⟩

/-- Pair by pair rule in Definition 4.5. The singleton [1] yields no
positive columns. An even singleton is primitive against a padded zero. -/
def bvPairs : DualPart → DualPart
  | [] => []
  | [x] => if x % 2 = 0 then [x - 1, 1] else if x = 1 then [] else [x - 1]
  | x :: y :: xs =>
      if x = y then x :: y :: bvPairs xs else (x - 1) :: (y + 1) :: bvPairs xs

def bvCols (dp : DualPart) : RootType → DualPart
  | .C | .M => bvPairs dp
  | .Bplus | .Bminus => (dp.headD 0 + 1) :: bvPairs dp.tail
  | .D => match dp with
    | [] => []
    | x :: xs => (x + 1) :: bvPairs xs

/-- Adjacent columns have equal parity, with implicit terminal zeros. -/
def PairParity : DualPart → Prop
  | [] => True
  | [x] => x % 2 = 0
  | x :: y :: xs => x % 2 = y % 2 ∧ PairParity xs

/-- Parity criterion for the classical nilpotent orbit, stated on columns. -/
def NilParity (cols : DualPart) (γ : RootType) : Prop :=
  match γ with
  | .C | .M => PairParity cols
  | .Bplus | .Bminus | .D => PairParity cols.tail

/-- All pair properties are proved simultaneously, before the possible
unpaired first column is added. -/
structure PairSpec (xs ys : DualPart) (p : ℕ) : Prop where
  sorted : ys.SortedGE
  positive : ∀ z ∈ ys, 0 < z
  parity : PairParity ys
  bound : ∀ b, (∀ z ∈ xs, z ≤ b) → ∀ z ∈ ys, z ≤ b
  sum : ys.sum + (xs.length % 2) * p = xs.sum

private theorem PairSpec.cons {ys : DualPart} {p u v : ℕ}
    (h : PairSpec xs ys p) (hu : 0 < v) (hv : v ≤ u)
    (he : u % 2 = v % 2) (hb : u ≤ x) (h' : ∀ z ∈ xs, z ≤ v)
    (hsum : u + v = x + y) :
    PairSpec (x :: y :: xs) (u :: v :: ys) p := by
  have hh := h.bound v h'
  constructor
  · apply List.Pairwise.sortedGE
    rw [List.pairwise_cons, List.pairwise_cons]
    refine ⟨?_, hh, h.sorted.pairwise⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hv
    · exact (hh z hz).trans hv
  · simp only [List.forall_mem_cons]
    exact ⟨hu.trans_le hv, hu, h.positive⟩
  · exact ⟨he, h.parity⟩
  · intro b hb'
    simp only [List.forall_mem_cons] at hb' ⊢
    exact ⟨hb.trans hb'.1, hv.trans (hb.trans hb'.1), h.bound b hb'.2.2⟩
  · have ha : (xs.length + 1 + 1) % 2 = xs.length % 2 := by omega
    simp only [List.sum_cons, List.length_cons, ha]
    have := h.sum
    omega

theorem bvPairs_spec (xs : DualPart) (p : ℕ) (hs : xs.SortedGE)
    (hp : ∀ x ∈ xs, 0 < x) (hg : ∀ x ∈ xs, x % 2 = p) :
    PairSpec xs (bvPairs xs) p := by
  match xs with
  | [] => exact ⟨by simp [bvPairs], by simp [bvPairs], trivial, by simp [bvPairs],
      by simp [bvPairs]⟩
  | [x] =>
    simp only [List.forall_mem_singleton] at hp hg
    rw [bvPairs]
    split_ifs with he h₁
    · constructor
      · apply List.Pairwise.sortedGE
        simp
        omega
      · simp; omega
      · rw [PairParity, PairParity]; exact ⟨by omega, trivial⟩
      · simp; omega
      · simp; omega
    · subst x
      exact ⟨by simp, by simp, trivial, by simp, by simp at hg ⊢; omega⟩
    · exact ⟨by simp, by simp; omega, by rw [PairParity]; omega, by simp; omega,
        by simp; omega⟩
  | x :: y :: xs =>
    have hxy := (List.pairwise_cons.mp hs.pairwise).1 y (by simp)
    have hy := (List.pairwise_cons.mp hs.pairwise.tail).1
    simp only [List.forall_mem_cons] at hp hg
    have ih := bvPairs_spec xs p hs.pairwise.tail.tail.sortedGE hp.2.2 hg.2.2
    rw [bvPairs]
    split
    · exact ih.cons hp.2.1 hxy (by omega) le_rfl hy rfl
    · exact ih.cons (by omega) (by omega) (by omega) (by omega)
        (fun z hz ↦ (hy z hz).trans (Nat.le_succ _)) (by omega)

/-- Dimension from the dual partition. -/
def orbitDim (dp : DualPart) : RootType → ℕ
  | .Bplus | .Bminus => dp.sum + 1
  | .C => dp.sum - 1
  | .M | .D => dp.sum

structure OrbitSpec (dp cols : DualPart) (γ : RootType) : Prop where
  sorted : cols.SortedGE
  positive : ∀ z ∈ cols, 0 < z
  nilParity : NilParity cols γ
  dimension : cols.sum = orbitDim dp γ

theorem OrbitInput.pairs (h : OrbitInput xs γ) :
    PairSpec xs (bvPairs xs) (oddRows γ).toNat :=
  bvPairs_spec xs _ h.sorted h.positive h.row_mod

private theorem orthogonal_cons (h : OrbitInput (x :: xs) γ)
    (hγ : γ = .Bplus ∨ γ = .Bminus ∨ γ = .D) :
    OrbitSpec (x :: xs) (bvCols (x :: xs) γ) γ := by
  have h' := h.tail.pairs
  have hb := h'.bound x (List.pairwise_cons.mp h.sorted.pairwise).1
  have hs : ((x + 1) :: bvPairs xs).SortedGE :=
    (List.pairwise_cons.mpr ⟨fun z hz ↦ (hb z hz).trans (Nat.le_succ _),
      h'.sorted.pairwise⟩).sortedGE
  have hp : ∀ z ∈ (x + 1) :: bvPairs xs, 0 < z :=
    List.forall_mem_cons.mpr ⟨Nat.succ_pos _, h'.positive⟩
  have ha := h'.sum
  rcases hγ with rfl | rfl | rfl
  · exact ⟨hs, hp, h'.parity, by
      simp [oddRows, RootType.dualDescent, bvCols, orbitDim] at ha ⊢; omega⟩
  · exact ⟨hs, hp, h'.parity, by
      simp [oddRows, RootType.dualDescent, bvCols, orbitDim] at ha ⊢; omega⟩
  · have hl := h.length_D rfl
    exact ⟨hs, hp, h'.parity, by
      simp [oddRows, RootType.dualDescent, bvCols, orbitDim] at ha hl ⊢; omega⟩

theorem bvCols_spec (h : OrbitInput xs γ) : OrbitSpec xs (bvCols xs γ) γ := by
  have hp := h.pairs
  have ha := hp.sum
  cases γ with
  | C =>
    have hl := h.length_C rfl
    exact ⟨hp.sorted, hp.positive, hp.parity, by simp [bvCols, orbitDim, oddRows, hl] at ha ⊢; omega⟩
  | M => exact ⟨hp.sorted, hp.positive, hp.parity, by simpa [bvCols, orbitDim, oddRows] using ha⟩
  | Bplus | Bminus | D =>
    cases xs with
    | cons _ _ => exact orthogonal_cons h (by simp)
    | nil => constructor <;> simp [bvCols, bvPairs, NilParity, PairParity, orbitDim]

/-- The actual Young diagram with the computed columns. -/
def bvDiagram (h : OrbitInput xs γ) : YoungDiagram :=
  YoungDiagram.ofColLens (bvCols xs γ) (bvCols_spec h).sorted

theorem bvDiagram_columns (h : OrbitInput xs γ) : (bvDiagram h).colLens = bvCols xs γ :=
  YoungDiagram.colLens_ofColLens (bvCols_spec h).positive

end DualPart

namespace YoungDiagram

/-- Column sequences use zero outside the actual width of the diagram. -/
theorem colLens_getD (μ : YoungDiagram) (i : ℕ) : μ.colLens.getD i 0 = μ.colLen i := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < μ.colLens.length
  · rw [List.getElem?_eq_getElem h]
    exact getElem_colLens h
  · rw [List.getElem?_eq_none (Nat.le_of_not_gt h)]
    suffices μ.colLen i = 0 by simp [this]
    by_contra! hne
    have hh := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hne))
    exact h (by rw [length_colLens]; exact hh)

/-- The number of Jordan blocks of length i+1 is the difference of
two consecutive column lengths. -/
theorem row_count_eq_columns (μ : YoungDiagram) (i : ℕ) :
    μ.rowLens.count (i + 1) = μ.colLen i - μ.colLen (i + 1) := by
  rw [rowLens, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (List.nodup_range.filter _),
    List.toFinset_filter, List.toFinset_range, ← Nat.card_Ico]
  apply congrArg Finset.card
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, Function.comp_apply, beq_iff_eq, Finset.mem_Ico]
  have h₁ : j < μ.colLen 0 ↔ 0 < μ.rowLen j :=
    mem_iff_lt_colLen.symm.trans mem_iff_lt_rowLen
  have h₂ : j < μ.colLen i ↔ i < μ.rowLen j :=
    mem_iff_lt_colLen.symm.trans mem_iff_lt_rowLen
  have h₃ : j < μ.colLen (i + 1) ↔ i + 1 < μ.rowLen j :=
    mem_iff_lt_colLen.symm.trans mem_iff_lt_rowLen
  omega

theorem sum_colLens_eq_card (μ : YoungDiagram) : μ.colLens.sum = μ.card := by
  rw [colLens, sum_rowLens_eq_card, card_transpose]

end YoungDiagram

namespace DualPart

variable {xs : DualPart} {γ : RootType}

theorem PairParity.getD {xs : DualPart} (h : PairParity xs) (k : ℕ) :
    xs.getD (2 * k) 0 % 2 = xs.getD (2 * k + 1) 0 % 2 := by
  induction k generalizing xs with
  | zero =>
    match xs with
    | [] => rfl
    | [_] => exact h
    | _ :: _ :: _ => exact h.1
  | succ k ih =>
    rw [Nat.mul_succ]
    match xs with
    | [] => rfl
    | [_] => simp
    | _ :: _ :: xs =>
      simp only [List.getD_cons_succ]
      exact ih h.2

theorem NilParity.getD (h : NilParity xs γ) (k : ℕ) :
    let i := γ.pairStart k - 1
    xs.getD i 0 % 2 = xs.getD (i + 1) 0 % 2 := by
  have orth (hh : PairParity xs.tail) :
      xs.getD (2 * k + 1) 0 % 2 = xs.getD (2 * k + 1 + 1) 0 % 2 := by
    cases xs with
    | nil => rfl
    | cons _ _ => exact hh.getD k
  cases γ <;> simp [RootType.pairStart] <;> first | exact orth h | exact PairParity.getD h k

theorem bvDiagram_card (h : OrbitInput xs γ) : (bvDiagram h).card = orbitDim xs γ := by
  rw [← YoungDiagram.sum_colLens_eq_card, bvDiagram_columns, (bvCols_spec h).dimension]

/-- Even multiplicity of odd Jordan blocks for symplectic spaces and of
even blocks for orthogonal spaces, including the quaternionic families. -/
theorem bvDiagram_nilpotent (h : OrbitInput xs γ) (k : ℕ) :
    Even ((bvDiagram h).rowLens.count (γ.pairStart k)) := by
  have hp := (bvCols_spec h).nilParity.getD k
  dsimp only at hp
  rw [← bvDiagram_columns h, YoungDiagram.colLens_getD, YoungDiagram.colLens_getD] at hp
  have hi : γ.pairStart k > 0 := by cases γ <;> simp [RootType.pairStart]
  have he := (bvDiagram h).row_count_eq_columns (γ.pairStart k - 1)
  rw [Nat.sub_add_cancel hi] at he hp
  rw [he, Nat.even_iff]
  omega

end DualPart

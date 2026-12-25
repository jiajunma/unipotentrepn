import CombUnipotent.Orbit.BV

/-!
# Descent of nilpotent diagrams

This is the partition calculation of Lemma 4.7 and Lemma 10.10.
The geometric rule for the moment map is Lemma 4.4. We work with column
lengths, including the cases of width zero and of a padded zero row.
-/

namespace DualPart

variable {xs : DualPart} {x y : ℕ} {γ : RootType}

/-- Append boxes below the first column (which can be empty). -/
def addFirst (d : ℕ) : DualPart → DualPart
  | [] => if d = 0 then [] else [d]
  | u :: us => (u + d) :: us

@[simp] theorem addFirst_cons (d u : ℕ) (xs : DualPart) :
    addFirst d (u :: xs) = (u + d) :: xs := rfl

@[simp] theorem addFirst_zero (xs : DualPart) : addFirst 0 xs = xs := by
  cases xs <;> simp [addFirst]

@[simp] theorem sum_addFirst (d : ℕ) (xs : DualPart) :
    (addFirst d xs).sum = xs.sum + d := by
  cases xs <;> simp [addFirst]
  · split <;> simp_all
  · omega

/-- The operation of Lemma 4.4 on column lists. -/
def momentDescent (cols : DualPart) (N' : ℕ) : DualPart :=
  addFirst (N' - cols.tail.sum) cols.tail

def RegularDescent (cols : DualPart) (N' : ℕ) : Prop :=
  N' = cols.tail.sum ∨ (cols.tail.sum < N' ∧ cols.getD 0 0 = cols.getD 1 0)

/-- Definition 10.1 for B, C, D and the metaplectic label M. -/
def GoodDescent (cols : DualPart) (γ : RootType) (N' : ℕ) : Prop :=
  RegularDescent cols N' ∧ match γ with
  | .Bplus | .Bminus | .D => cols.getD 0 0 > cols.getD 1 0
  | .C | .M => N' - cols.tail.sum ∈ ({0, 1} : Set ℕ)

/-- A balanced first pair. -/
def balancedHead : DualPart → Bool
  | x :: y :: _ => x == y
  | _ => false

/-- Extra box at a balanced initial pair, and also for the empty
metaplectic input (whose B descent has dimension one). -/
def bvExtra (dp : DualPart) (γ : RootType) : ℕ :=
  match γ with
  | .C => (balancedHead dp).toNat
  | .M => if dp = [] then 1 else (balancedHead dp).toNat
  | _ => 0

theorem bvExtra_le (dp : DualPart) (γ : RootType) : bvExtra dp γ ≤ 1 := by
  cases hh : balancedHead dp <;> cases γ <;> simp [bvExtra, hh]
  split <;> decide

theorem bvExtra_balanced (h : OrbitInput xs γ) (he : bvExtra xs γ ≠ 0) :
    (bvCols xs γ).getD 0 0 = (bvCols xs γ).getD 1 0 := by
  cases γ <;> simp [bvExtra] at he
  all_goals
    match xs with
    | [] => rfl
    | [_] => simp [balancedHead] at he
    | x :: y :: xs =>
      by_cases hxy : x = y
      · subst y
        simp [bvCols, bvPairs]
      · simp [balancedHead, hxy] at he

/-- The exact identity for duality and descent. The extra column box
in a balanced pair is the only discrepancy for a positive source row. -/
theorem bvCols_descent (h : OrbitInput xs γ) :
    bvCols (orbitDescent xs γ) γ.dualDescent =
      addFirst (bvExtra xs γ) (bvCols xs γ).tail := by
  match xs with
  | [] =>
    cases γ <;> simp [bvCols, bvPairs, orbitDescent, bvExtra, balancedHead,
      RootType.dualDescent, addFirst]
  | [x] =>
    have hm := h.head_mod
    cases γ <;> simp [oddRows] at hm <;>
      simp [bvCols, bvPairs, orbitDescent, bvExtra, balancedHead, RootType.dualDescent,
        hm]
    split <;> rfl
  | x :: y :: xs =>
    cases γ <;> by_cases hxy : x = y <;>
      simp [bvCols, bvPairs, orbitDescent, bvExtra, balancedHead, RootType.dualDescent,
        hxy]

theorem bvCols_dimension_step (h : OrbitInput xs γ) :
    orbitDim (orbitDescent xs γ) γ.dualDescent =
      (bvCols xs γ).tail.sum + bvExtra xs γ := by
  rw [← (bvCols_spec h.descent).dimension, bvCols_descent h, sum_addFirst]

/-- The image inequality and the output of the moment-map rule in Lemma 4.7. -/
theorem bv_moment_descent (h : OrbitInput xs γ) :
    let N' := orbitDim (orbitDescent xs γ) γ.dualDescent
    (bvCols xs γ).tail.sum ≤ N' ∧
    momentDescent (bvCols xs γ) N' = bvCols (orbitDescent xs γ) γ.dualDescent := by
  dsimp only
  rw [bvCols_dimension_step h, bvCols_descent h, momentDescent, Nat.add_sub_cancel_left]
  exact ⟨Nat.le_add_right _ _, rfl⟩

theorem bv_regular (h : OrbitInput xs γ) :
    RegularDescent (bvCols xs γ) (orbitDim (orbitDescent xs γ) γ.dualDescent) := by
  rw [RegularDescent, bvCols_dimension_step h]
  by_cases he : bvExtra xs γ = 0
  · exact Or.inl (by simp [he])
  · exact Or.inr ⟨by omega, bvExtra_balanced h he⟩

private theorem strict_head (h : OrbitInput (x :: xs) γ) :
    x + 1 > (bvPairs xs).headD 0 := by
  have hb := h.tail.pairs.bound x (List.pairwise_cons.mp h.sorted.pairwise).1
  cases he : bvPairs xs with
  | nil => simp
  | cons y ys =>
    rw [he] at hb
    exact Nat.lt_succ_of_le (hb y (by simp))

theorem bv_first_gt_second (h : OrbitInput xs γ)
    (ho : γ = .Bplus ∨ γ = .Bminus ∨ γ = .D)
    (hn : γ = .D → xs ≠ []) :
    (bvCols xs γ).getD 0 0 > (bvCols xs γ).getD 1 0 := by
  cases xs with
  | nil =>
    rcases ho with rfl | rfl | rfl
    · decide
    · decide
    · exact (hn rfl rfl).elim
  | cons x xs =>
    have h' := strict_head h
    rcases ho with rfl | rfl | rfl <;>
      simp only [bvCols, List.headD_cons, List.tail_cons, List.getD_cons_zero,
        List.getD_cons_succ] <;>
      cases he : bvPairs xs <;> rw [he] at h' <;> exact h'

/-- The partition assertion of Lemma 10.10 for ordinary real types. -/
theorem bv_good (h : OrbitInput xs γ) (hn : γ = .D → xs ≠ []) :
    GoodDescent (bvCols xs γ) γ (orbitDim (orbitDescent xs γ) γ.dualDescent) := by
  refine ⟨bv_regular h, ?_⟩
  have he : orbitDim (orbitDescent xs γ) γ.dualDescent - (bvCols xs γ).tail.sum ∈
      ({0, 1} : Set ℕ) := by
    rw [bvCols_dimension_step h, Nat.add_sub_cancel_left]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    have := bvExtra_le xs γ
    omega
  cases γ <;> first | exact he | exact bv_first_gt_second h (by simp) hn

/-- The quaternionic clause of Definition 10.1. Only the C* case needs
the absence of a balanced first pair. -/
theorem bv_good_quaternionic (h : OrbitInput xs γ) (hg : γ = .C ∨ γ = .D)
    (hq : γ = .C → balancedHead xs = false) :
    RegularDescent (bvCols xs γ) (orbitDim (orbitDescent xs γ) γ.dualDescent) ∧
    orbitDim (orbitDescent xs γ) γ.dualDescent = (bvCols xs γ).tail.sum := by
  refine ⟨bv_regular h, ?_⟩
  rw [bvCols_dimension_step h]
  rcases hg with rfl | rfl
  · simp [bvExtra, hq rfl]
  · simp [bvExtra]

end DualPart

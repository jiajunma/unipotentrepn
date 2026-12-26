import CombUnipotent.Orbit.Levi

/-! # Exact interleaving of the two GL lists and the classical columns -/

namespace BMSZ.Orbit.Levi

variable {xs bs : DualPart} {i j : ℕ}

/-- Number of residual columns preceding the i-th GL pair. Place
a pair before ties. Continue through the zero padding so that every
power of the residual matrix is reached. -/
def cut (xs bs : DualPart) : ℕ → ℕ
  | 0 => 0
  | i+1 => if bs.getD i 0 = 0 then xs.length+i+1 else width xs (bs.getD i 0)

theorem width_le (xs : DualPart) (r : ℕ) : width xs r ≤ xs.length :=
  List.countP_le_length

theorem width_anti (hs : xs.SortedGE) : Antitone (width xs) := by
  intro i j h
  by_contra! he
  have := h.trans_lt ((width_iff hs j _).mp he)
  exact lt_irrefl _ ((width_iff hs i _).mpr this)

theorem column_anti (hs : xs.SortedGE) : Antitone (fun i ↦ xs.getD i 0) := by
  intro i j h
  by_contra! he
  have := h.trans_lt ((width_iff hs _ _).mpr he)
  exact lt_irrefl _ ((width_iff hs _ _).mp this)

theorem cut_mono (hs : xs.SortedGE) (hb : bs.SortedGE) : Monotone (cut xs bs) := by
  apply monotone_nat_of_le_succ
  rintro (_|i)
  · exact Nat.zero_le _
  have h : bs.getD (i+1) 0 ≤ bs.getD i 0 := column_anti hb i.le_succ
  rw [cut,cut]
  have := width_anti hs h
  have := width_le xs (bs.getD i 0)
  split_ifs <;> omega

theorem cut_exists (xs bs : DualPart) (j : ℕ) :
    ∃ i, cut xs bs i ≤ j ∧ j ≤ cut xs bs (i+1) := by
  have h : ∃ i, j ≤ cut xs bs (i+1) := by
    refine ⟨bs.length+j,?_⟩
    rw [cut,List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega),Option.getD_none,ite_eq_left rfl]
    omega
  refine ⟨Nat.find h,?_,Nat.find_spec h⟩
  cases he : Nat.find h with
  | zero => exact Nat.zero_le _
  | succ i => exact le_of_not_ge (Nat.find_min h (m := i) (by omega))

theorem pair_height (hs : xs.SortedGE) (hb : bs.SortedGE) (i : ℕ) {e : ℕ} (he : e ≤ 1) :
    (glRaw xs bs).getD (2*i+cut xs bs (i+1)+e) 0 = bs.getD i 0 := by
  apply eq_of_forall_lt_iff
  intro r
  rw [← width_iff (glRaw_sorted _ _),glRaw_width,cut]
  have hx := width_iff hb r i
  split
  · have := width_le xs r; omega
  · rcases lt_or_ge r (bs.getD i 0) with h|h
    · have := width_anti hs h.le; omega
    · have := width_anti hs h; omega

theorem pair_first (hs : xs.SortedGE) (hb : bs.SortedGE) (i : ℕ) :
    (glRaw xs bs).getD (2*i+cut xs bs (i+1)) 0 = bs.getD i 0 :=
  pair_height hs hb i (e := 0) (by decide)

theorem single_height (hs : xs.SortedGE) (hb : bs.SortedGE)
    (hl : cut xs bs i ≤ j) (hr : j < cut xs bs (i+1)) :
    (glRaw xs bs).getD (2*i+j) 0 = xs.getD j 0 := by
  have he : bs.getD i 0 ≤ xs.getD j 0 := by
    rw [cut] at hr
    split at hr
    · omega
    · exact ((width_iff hs _ _).mp hr).le
  apply eq_of_forall_lt_iff
  intro r
  rw [← width_iff (glRaw_sorted _ _),glRaw_width]
  have hx := width_iff hs r j
  have hg := width_iff hb r i
  by_cases hh : r < xs.getD j 0
  · have : i ≤ width bs r := by
      cases i with
      | zero => omega
      | succ i =>
        rw [cut] at hl
        split at hl
        · have := width_le xs r; omega
        · have := width_iff hs (bs.getD i 0) j
          have := width_iff hb r i
          omega
    omega
  omega

theorem merge_rank (hs : xs.SortedGE) (hb : bs.SortedGE)
    (hl : cut xs bs i ≤ j) (hr : j ≤ cut xs bs (i+1)) :
    ranks (glRaw xs bs) (2*i+j) = 2 * ranks bs i + ranks xs j := by
  induction i generalizing j with
  | zero =>
    induction j, hl using Nat.le_induction with
    | base => simp only [cut,mul_zero,zero_add,ranks_zero,glRaw_sum]; omega
    | succ j hj ih =>
      have := ih (by omega)
      rw [ranks_step (glRaw xs bs),single_height hs hb hj hr,ranks_step xs] at this
      rw [← Nat.add_assoc]
      omega
  | succ i ih =>
    induction j, hl using Nat.le_induction with
    | base =>
      have h := ih (cut_mono hs hb (show i ≤ i+1 from i.le_succ)) le_rfl
      rw [ranks_step (glRaw xs bs),ranks_step (glRaw xs bs) (_+1),
        pair_first hs hb i,pair_height hs hb i le_rfl,ranks_step bs] at h
      rw [show 2*(i+1)+cut xs bs (i+1) = 2*i+cut xs bs (i+1)+1+1 by omega]
      omega
    | succ j hj ih' =>
      have := ih' (by omega)
      rw [ranks_step (glRaw xs bs),single_height hs hb hj hr,ranks_step xs] at this
      rw [← Nat.add_assoc]
      omega

/-- For each power the raw rank is attained by distributing its
exponent among the three blocks. -/
theorem distribute (hs : xs.SortedGE) (hb : bs.SortedGE) (n : ℕ) :
    ∃ a b c, n = a+(b+c) ∧
      ranks (glRaw xs bs) n = ranks bs a + ranks xs b + ranks bs c := by
  have h : ∃ i, n < 2*(i+1)+cut xs bs (i+1) := ⟨n,by omega⟩
  let i := Nat.find h
  have hr : n < 2*(i+1)+cut xs bs (i+1) := Nat.find_spec h
  have hl : 2*i+cut xs bs i ≤ n := by
    cases hi : i with
    | zero => simp [cut]
    | succ k => exact le_of_not_gt (Nat.find_min h (m := k) (by change k < i; omega))
  by_cases he : n ≤ 2*i+cut xs bs (i+1)
  · refine ⟨i,n-2*i,i,by omega,?_⟩
    have := merge_rank hs hb (i := i) (j := n-2*i) (by omega) (by omega)
    rw [show 2*i+(n-2*i) = n by omega] at this
    omega
  refine ⟨i+1,cut xs bs (i+1),i,by omega,?_⟩
  have := merge_rank hs hb (cut_mono hs hb (show i ≤ i+1 from i.le_succ)) le_rfl
  rw [ranks_step (glRaw xs bs),pair_first hs hb i,ranks_step bs,
    show 2*i+cut xs bs (i+1)+1 = n by omega] at this
  rw [ranks_step bs i]
  omega

end BMSZ.Orbit.Levi

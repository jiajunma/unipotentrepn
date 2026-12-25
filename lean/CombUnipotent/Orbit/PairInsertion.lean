import CombUnipotent.Orbit.DualRanks

/-!
# Insertion of a repeated bad row

The same cut in the dual rows and the proposed BV columns works in
both lists. Heights of good parity change by at most one. Heights of
bad parity already present keep their value.
-/

namespace BMSZ.Orbit

variable {xs ys zs ws : DualPart} {o : Bool} {q i k j : ℕ}

/-- The three pieces of the rank sequence upon inserting k,k after i entries. -/
structure InsertTwo (xs zs : DualPart) (k i : ℕ) : Prop where
  left : ∀ j, j ≤ i → ranks zs j = ranks xs j + 2*k
  mid : ranks zs (i+1) = ranks xs i + k
  right : ∀ j, i ≤ j → ranks zs (j+2) = ranks xs j

theorem InsertTwo.size (h : InsertTwo xs zs k i) :
    zs.sum = xs.sum + 2*k := h.left 0 (Nat.zero_le _)

theorem InsertTwo.first (h : InsertTwo xs zs k i) : zs.getD i 0 = k := by
  have := h.left _ le_rfl
  have := h.mid
  have := ranks_step zs i
  omega

theorem InsertTwo.second (h : InsertTwo xs zs k i) : zs.getD (i+1) 0 = k := by
  have := h.mid
  have := h.right _ le_rfl
  have he := ranks_step zs (i+1)
  rw [show i+1+1=i+2 from rfl] at he
  omega

theorem InsertTwo.before (h : InsertTwo xs zs k i) (hj : j < i) :
    zs.getD j 0 = xs.getD j 0 := by
  have := h.left _ hj.le
  have := h.left (j+1) hj
  have := ranks_step xs j
  have := ranks_step zs j
  omega

theorem InsertTwo.after (h : InsertTwo xs zs k i) (hj : i ≤ j) :
    zs.getD (j+2) 0 = xs.getD j 0 := by
  have := h.right _ hj
  have := h.right (j+1) (by omega)
  have := ranks_step xs j
  have he := ranks_step zs (j+2)
  rw [show j+2+1=j+1+2 from rfl] at he
  omega

theorem InsertTwo.cons (h : InsertTwo xs zs k i) (x : ℕ) :
    InsertTwo (x::xs) (x::zs) k (i+1) := by
  refine ⟨?_,h.mid,?_⟩
  · rintro (_|j) hj
    · simp only [ranks_zero,List.sum_cons,h.size,Nat.add_assoc]
    · exact h.left _ (Nat.succ_le_succ_iff.mp hj)
  · rintro (_|j) hj
    · contradiction
    · exact h.right _ (Nat.succ_le_succ_iff.mp hj)

theorem exists_insert_two (k i : ℕ) (hk : 0 < k) (hs : xs.SortedGE)
    (hl : ∀ j, j < i → k ≤ xs.getD j 0) (hr : xs.getD i 0 ≤ k) :
    ∃ zs : DualPart, zs.SortedGE ∧ zs.Perm (k::k::xs) ∧ InsertTwo xs zs k i := by
  induction i generalizing xs with
  | zero =>
    refine ⟨k::k::xs, sorted_cons.mpr ⟨le_rfl,sorted_cons.mpr ⟨hr,hs⟩⟩,
      List.Perm.refl _,?_,?_,?_⟩
    · intro j hj
      obtain rfl := Nat.eq_zero_of_le_zero hj
      simp; omega
    · simp [Nat.add_comm]
    · intro j _; rfl
  | succ i ih =>
    have h₁ := hl 0 (by omega)
    cases xs with
    | nil => simp at h₁; omega
    | cons x xs =>
      change k ≤ x at h₁
      have ht := List.pairwise_cons.mp hs.pairwise
      obtain ⟨zs,hz,hp,hi⟩ := ih ht.2.sortedGE
        (fun j hj ↦ hl (j+1) (Nat.succ_lt_succ hj)) hr
      refine ⟨x::zs, List.Pairwise.sortedGE (List.pairwise_cons.mpr ⟨?_,hz.pairwise⟩),
        (hp.cons x).trans ?_,hi.cons x⟩
      · intro a ha
        have := hp.mem_iff.mp ha
        simp only [List.mem_cons,or_self_left] at this
        rcases this with rfl | h
        · exact h₁
        · exact ht.1 a h
      · exact (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))

theorem inserted_of_perm (hk : 0 < k) (hs : xs.SortedGE) (ht : zs.SortedGE)
    (hp : zs.Perm (k :: k :: xs)) (hl : ∀ j, j < i → k ≤ xs.getD j 0)
    (hr : xs.getD i 0 ≤ k) : InsertTwo xs zs k i := by
  obtain ⟨ws,hg,hw,hi⟩ := exists_insert_two k i hk hs hl hr
  have he := List.Perm.eq_of_pairwise' hg.pairwise ht.pairwise (hw.trans hp.symm)
  exact he ▸ hi

/-- Insert at the beginning of the block of equal k's. -/
structure Cut (xs : DualPart) (k i : ℕ) : Prop where
  left : ∀ j, j < i → k < xs.getD j 0
  right : xs.getD i 0 ≤ k

theorem cut_width (hs : xs.SortedGE) (k : ℕ) : Cut xs k (width xs k) :=
  ⟨fun j ↦ (width_iff hs k j).mp, le_of_not_gt fun h ↦
    (Nat.lt_irrefl _ ((width_iff hs k _).mpr h))⟩

theorem Cut.ne (h : Cut xs k (j+1)) : xs.getD j 0 ≠ xs.getD (j+1) 0 :=
  ne_of_gt (h.right.trans_lt (h.left j (Nat.lt_succ_self _)))

theorem BVData.insert_both (h : BVData o q xs ys) (hk : 0 < k) (hq : k%2 = q)
    (hc : Cut xs k i)
    (hz : zs.SortedGE) (hw : ws.SortedGE)
    (hp : zs.Perm (k::k::xs)) (hp' : ws.Perm (k::k::ys)) :
    InsertTwo xs zs k i ∧ InsertTwo ys ws k i := by
  refine ⟨inserted_of_perm hk h.sorted hz hp (fun j hj ↦ (hc.left j hj).le) hc.right,
    inserted_of_perm hk h.valid.sorted hw hp' ?_ ?_⟩
  · intro j hj
    have := h.estimate.close j
    have := hc.left j hj
    omega
  · have := h.estimate.close i
    have := hc.right
    by_cases he : xs.getD i 0 = k
    · rw [h.keep i (by omega) (by rw [he,hq]),he]
    · omega

theorem BVData.cut_even (h : BVData o q xs ys) (hc : Cut xs k i)
    (hi : i%2 ≠ o.toNat) : ranks xs i % 2 = 0 ∧ ranks ys i = ranks xs i + q := by
  cases i with
  | zero =>
    have ho : o = true := by cases o <;> simp_all
    exact ⟨h.source.zero ho,h.initial ho⟩
  | succ i =>
    have hx : ranks xs (i+1) % 2 ≠ 1 := fun he ↦ hc.ne (h.source.cut i hi he).1
    have hy : ¬ranks ys (i+1) < ranks xs (i+1) + q :=
      fun he ↦ hc.ne (h.estimate.pinned i hi he).1
    have := (h.estimate.bounds (i+1)).1
    omega

section Simultaneous

variable (h : BVData o q xs ys) (hc : Cut xs k i)
    (hx : InsertTwo xs zs k i) (hy : InsertTwo ys ws k i)

include h hc hy in
theorem BVData.insert_even (hq : k%2 = q) : EvenRanks o (ranks ws) := by
  intro j hj
  by_cases hl : j ≤ i
  · rw [hy.left j hl]
    have := h.valid.even j hj
    omega
  by_cases hm : j = i+1
  · subst j
    have ho : o.toNat ≤ 1 := by cases o <;> decide
    obtain ⟨hr,he⟩ := h.cut_even hc (by omega)
    rw [hy.mid,he]
    omega
  obtain ⟨a,rfl⟩ := show ∃ a, j = a+2 from ⟨j-2,by omega⟩
  rw [hy.right a (by omega)]
  exact h.valid.even a (by omega)

include h hc hx in
theorem BVData.insert_source (hq : k%2 = q) : DualParity o q zs := by
  constructor
  · intro ho
    rw [hx.size]
    have := h.source.zero ho
    omega
  intro j hj he
  by_cases hl : j+1 < i
  · rw [hx.left _ hl.le] at he
    rw [hx.before (by omega : j < i),hx.before hl]
    exact h.source.cut j hj (by omega)
  by_cases hm : j+1 = i
  · subst i
    rw [hx.left _ le_rfl] at he
    have := (h.cut_even hc hj).1
    omega
  by_cases hm' : j = i
  · subst j
    rw [hx.first,hx.second]; exact ⟨rfl,hq⟩
  by_cases hr : j = i+1
  · subst j
    rw [hx.right i le_rfl] at he
    have := (h.cut_even hc (by omega)).1
    omega
  obtain ⟨a,rfl⟩ := show ∃ a, j = a+2 from ⟨j-2,by omega⟩
  rw [hx.right (a+1) (by omega)] at he
  rw [hx.after (by omega : i ≤ a),hx.after (by omega : i ≤ a+1)]
  exact h.source.cut a (by omega) he

include h hc hx hy in
theorem BVData.insert_bounds : BVBounds o q zs ws := by
  constructor
  · intro j
    by_cases hl : j ≤ i
    · rw [hx.left j hl,hy.left j hl]
      have := h.estimate.bounds j
      omega
    by_cases hm : j = i+1
    · subst j
      rw [hx.mid,hy.mid]
      have := h.estimate.bounds i
      omega
    obtain ⟨a,rfl⟩ := show ∃ a, j = a+2 from ⟨j-2,by omega⟩
    rw [hx.right a (by omega),hy.right a (by omega)]
    exact h.estimate.bounds a
  intro j hj he
  by_cases hl : j+1 < i
  · rw [hx.left _ hl.le,hy.left _ hl.le] at he
    have h₁ : j < i := by omega
    have h₂ : j+2 ≤ i := by omega
    rw [hx.before h₁,hx.before hl,hx.left j h₁.le,hy.left j h₁.le,
      hx.left _ h₂,hy.left _ h₂]
    obtain ⟨ha,hb,hd⟩ := h.estimate.pinned j hj (by omega)
    exact ⟨ha,by omega,by omega⟩
  by_cases hm : j+1 = i
  · subst i
    rw [hx.left _ le_rfl,hy.left _ le_rfl] at he
    have := (h.cut_even hc hj).2
    omega
  by_cases hm' : j = i
  · subst j
    rw [hx.mid,hy.mid] at he
    rw [hx.first,hx.second,hx.left _ le_rfl,hy.left _ le_rfl,
      hx.right _ le_rfl,hy.right _ le_rfl]
    omega
  by_cases hr : j = i+1
  · subst j
    rw [hx.right i le_rfl,hy.right i le_rfl] at he
    have := (h.cut_even hc (by omega)).2
    omega
  obtain ⟨a,rfl⟩ := show ∃ a, j = a+2 from ⟨j-2,by omega⟩
  have ha : i ≤ a := by omega
  rw [hx.right (a+1) (by omega),hy.right (a+1) (by omega)] at he
  rw [hx.after ha,hx.after (by omega : i ≤ a+1),hx.right _ ha,hy.right _ ha,
    hx.right (a+2) (by omega),hy.right (a+2) (by omega)]
  exact h.estimate.pinned a (by omega) he

include h hc hx hy in
theorem BVData.insert (hq : k%2 = q) (hs : zs.SortedGE) (ht : ws.SortedGE) :
    BVData o q zs ws := by
  refine ⟨hs,⟨ht,parity_iff_even.mpr (h.insert_even hc hy hq)⟩,
    h.insert_source hc hx hq,h.insert_bounds hc hx hy,?_,?_⟩
  · intro ho
    rw [hx.size,hy.size,h.initial ho]; omega
  · intro j
    by_cases hl : j < i
    · rw [hx.before hl,hy.before hl]; exact h.keep j
    by_cases hm : j = i
    · subst j; rw [hx.first,hy.first]; simp
    by_cases hr : j = i+1
    · subst j; rw [hx.second,hy.second]; simp
    obtain ⟨a,rfl⟩ := show ∃ a, j = a+2 from ⟨j-2,by omega⟩
    have ha : i ≤ a := by omega
    rw [hx.after ha,hy.after ha]
    exact h.keep a

end Simultaneous

theorem BVData.glRaw (h : BVData o q xs ys) {bs : DualPart}
    (hb : ∀ k ∈ bs, 0 < k ∧ k%2 = q) :
    BVData o q (glRaw xs bs) (glRaw ys bs) := by
  induction bs with
  | nil =>
    rw [glRaw_nil h.sorted,glRaw_nil h.valid.sorted]
    exact h
  | cons k bs ih =>
    obtain ⟨⟨hk,hq⟩,ht⟩ := List.forall_mem_cons.mp hb
    have hp := ih ht
    have hc := cut_width hp.sorted k
    obtain ⟨hx,hy⟩ := hp.insert_both hk hq hc (glRaw_sorted _ _)
      (glRaw_sorted _ _) (glRaw_step xs k bs) (glRaw_step ys k bs)
    exact hp.insert hc hx hy hq (glRaw_sorted _ _) (glRaw_sorted _ _)

open DualPart in
/-- The raw induction in (2.11) is already a classical partition. -/
theorem glInduce_bv (h : OrbitInput xs γ) (hb : ∀ k ∈ ys, 0 < k ∧ k%2 = badParity γ) :
    glInduce (orthogonal (ordinary γ)) (bvCols xs γ) ys = glRaw (bvCols xs γ) ys :=
  collapse_fixed ((bvData_good h).glRaw hb).valid

end BMSZ.Orbit

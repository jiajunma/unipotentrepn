import CombUnipotent.CountingProof.LegacyTwist

/-! # Equality of the four C branch outputs as words, including empty inputs -/

namespace BMSZ.Counting.LegacyTwist

open DualPart DualPart.Counting LegacyFill ShapeShiftC
open Classical

variable {P Q P' Q' : YoungDiagram} {k m : ℕ}

private theorem left_r (a : ℕ) : leftColor a = .r ↔ a = 1 := by
  match a with | 0 | 1 | 2 | 3 | _+4 => simp [leftColor]

private theorem left_c (a : ℕ) : leftColor a = .c ↔ a = 2 := by
  match a with | 0 | 1 | 2 | 3 | _+4 => simp [leftColor]

private theorem left_d (a : ℕ) : leftColor a = .d ↔ a = 3 := by
  match a with | 0 | 1 | 2 | 3 | _+4 => simp [leftColor]

private theorem second_height (r : Rel P Q P' Q') (t : PBPSet .C P' Q')
    (h : encode t (Q'.colLen 0) 1 = 2) : P'.colLen 1 = Q'.colLen 0 + 1 := by
  have ho := (encode_valid t).outside (Q'.colLen 0) 1
  have hb := P.colLen_anti 0 1 (by decide)
  have : P'.colLen 1 = P.colLen 1 := r.tailP 0
  have := r.right
  omega

private theorem penult_range (r : Rel P Q P' Q') (t : PBPSet .C P' Q') :
    (encode t (Q.colLen 0 - 1) 0 = 1 ∨ encode t (Q.colLen 0 - 1) 0 = 2) ∧
      encode t (Q.colLen 0) 0 ≠ 0 := by
  have h := encode_valid t
  have hlo := h.dot (Q.colLen 0 - 1) 0
  have hhi := h.dot (Q.colLen 0) 0
  have hout := h.outside (Q.colLen 0) 0
  have hmax := h.bound (Q.colLen 0) 0
  have := r.left
  have := r.right
  have := r.le
  have hv := h.vert (Q.colLen 0 - 1) (Q.colLen 0) 0 (by omega)
  unfold V at hv
  omega

private theorem first_left (r : Rel P Q P' Q') (t : PBPSet .C P' Q') :
    let k := Q'.colLen 0
    let m := Q.colLen 0
    let p := encode t
    let f := column t.val.P 0
    let u := (shapeShiftCEquiv r).symm t
    column u.val.P 0 =
      (if p (m-1) 0 = 2 ∧ prev p k 0 = 1 then f.take (k-1) ++ [.c] else f.take k)
        ++ [leftColor (oldLast p k m)] := by
  let k := Q'.colLen 0
  let m := Q.colLen 0
  let p := encode t
  let u := (shapeShiftCEquiv r).symm t
  have hk : k < m := lt_of_lt_of_le (by exact Nat.lt_of_succ_le r.right.le) r.le
  have hu : u.val.P.shape.colLen 0 = k + 1 := by rw [u.property.2.1, r.right]
  have ht : t.val.P.shape.colLen 0 = m + 1 := by rw [t.property.2.1, r.left]
  have hL (i : ℕ) : u.val.P.paint i 0 = leftColor (downCol p k m i) := rfl
  have hs (i : ℕ) (hi : i < k)
      (hn : ¬ (i + 1 = k ∧ p (m-1) 0 = 2 ∧ p i 0 = 1)) :
      u.val.P.paint i 0 = t.val.P.paint i 0 := by
    rw [hL, downCol, ite_eq_left hi, ite_eq_right hn, read_left]
  have he : u.val.P.paint k 0 = leftColor (oldLast p k m) := by
    rw [hL, downCol, ite_eq_right (lt_irrefl _), ite_eq_left rfl]
  dsimp only
  rw [column_snoc hu, he]
  congr 1
  split
  · rename_i hc
    change p (m-1) 0 = 2 ∧ prev p k 0 = 1 at hc
    have hp : k ≠ 0 := by
      intro h
      simp [prev,h] at hc
    have hr : p (k-1) 0 = 1 := by simpa only [prev, ite_eq_right hp] using hc.2
    have hlast : u.val.P.paint (k-1) 0 = .c := by
      rw [hL, downCol, ite_eq_left (by omega), ite_eq_left ⟨by omega, hc.1, hr⟩]
      rfl
    have ht' := take_snoc (D := u.val.P) (j := 0) (k := k-1) (by omega)
    rw [show k - 1 + 1 = k by omega, hlast] at ht'
    rw [ht']
    congr 1
    exact take_eq (by omega) (by omega) fun i hi ↦ hs i (by omega) (by omega)
  · rename_i hn
    change ¬ (p (m-1) 0 = 2 ∧ prev p k 0 = 1) at hn
    apply take_eq (by omega) (by omega)
    intro i hi
    apply hs i hi
    rintro ⟨heq, hc, hr⟩
    exact hn ⟨hc, by rw [prev, ite_eq_right (by omega), show k-1 = i by omega, hr]⟩

private theorem second_left (r : Rel P Q P' Q') (t : PBPSet .C P' Q') :
    let k := Q'.colLen 0
    let m := Q.colLen 0
    let g := column t.val.P 1
    let u := (shapeShiftCEquiv r).symm t
    column u.val.P 1 = if exceptional (encode t) k m then g.take k ++ [.r] else g := by
  let k := Q'.colLen 0
  let m := Q.colLen 0
  let u := (shapeShiftCEquiv r).symm t
  have hlen : u.val.P.shape.colLen 1 = t.val.P.shape.colLen 1 := by
    rw [u.property.2.1, t.property.2.1, r.tailP 0]
  have hL (i : ℕ) : u.val.P.paint i 1 =
      leftColor (down (encode t) k m i 1) := rfl
  dsimp only
  split
  · rename_i he
    have ht : t.val.P.shape.colLen 1 = k+1 := by
      rw [t.property.2.1, second_height r t he.2.2]
    have hlast : u.val.P.paint k 1 = .r := by
      rw [hL]
      simp [down, patch, k, m, he, leftColor]
    rw [column_snoc (hlen.trans ht), hlast]
    congr 1
    apply take_eq (by omega) (by omega)
    intro i hi
    rw [hL, read_left]
    simp [down, patch, hi.ne, k]
  · rename_i he
    apply column_eq hlen
    intro i _
    rw [hL, read_left]
    by_cases hi : i = k
    · subst i; simp [down, patch, k, m, he]
    · simp [down, patch, hi]

private theorem first_right (r : Rel P Q P' Q') (t : PBPSet .C P' Q') :
    let k := Q'.colLen 0
    let m := Q.colLen 0
    let h := column t.val.Q 0
    let u := (shapeShiftCEquiv r).symm t
    column u.val.Q 0 =
      if oldLast (encode t) k m = 0 then h ++ [.dot] ++ List.replicate (m-k-1) .s
      else h ++ List.replicate (m-k) .s := by
  let k := Q'.colLen 0
  let m := Q.colLen 0
  let u := (shapeShiftCEquiv r).symm t
  have hk : k < m := lt_of_lt_of_le (Nat.lt_of_succ_le r.right.le) r.le
  have hu : u.val.Q.shape.colLen 0 = m := by rw [u.property.2.2]
  have ht : t.val.Q.shape.colLen 0 = k := by rw [t.property.2.2]
  have ht' : (column t.val.Q 0).length = k := by rw [column_length, ht]
  have he : (column u.val.Q 0).take k = column t.val.Q 0 := by
    have hn : (column u.val.Q 0).take k = (column t.val.Q 0).take k := by
      apply take_eq (by omega) ht.ge
      intro i hi
      rw [shapeShiftCEquiv_symm_Q, ite_eq_right (fun h ↦ hi.not_ge h.2.1)]
    rw [hn, List.take_of_length_le ht'.le]
  dsimp only
  split
  · rename_i ho
    have hdot : u.val.Q.paint k 0 = .dot := by
      rw [shapeShiftCEquiv_symm_Q, ite_eq_left ⟨rfl, le_rfl, hk⟩, ite_eq_left ⟨rfl, ho⟩]
    have hs : ∀ i, k+1 ≤ i → i < u.val.Q.shape.colLen 0 → u.val.Q.paint i 0 = .s := by
      intro i hi him
      rw [shapeShiftCEquiv_symm_Q, ite_eq_left ⟨rfl, by omega, by omega⟩,
        ite_eq_right (fun h ↦ by omega)]
    rw [column_suffix (n := m-k-1) .s (by omega) hs, take_snoc (by omega), he, hdot]
  · rename_i ho
    have hs : ∀ i, k ≤ i → i < u.val.Q.shape.colLen 0 → u.val.Q.paint i 0 = .s := by
      intro i hi him
      rw [shapeShiftCEquiv_symm_Q, ite_eq_left ⟨rfl, hi, by omega⟩,
        ite_eq_right (fun h ↦ ho h.2)]
    rw [column_suffix (n := m-k) .s (by omega) hs, he]

/-- The extra length test on the second word in line 1044 is forced by
the order of the erased shapes when the exceptional cell is c. -/
theorem adjacent_iff (r : Rel P Q P' Q') (t : PBPSet .C P' Q')
    (hr : encode t (Q.colLen 0 - 1) 0 = 1) :
    let k := Q'.colLen 0
    let m := Q.colLen 0
    let f := column t.val.P 0
    let g := column t.val.P 1
    (k + 1 = g.length ∧ g.getD (g.length-1) .dot = .c ∧ f.getD m .dot = .d) ↔
      exceptional (encode t) k m := by
  let k := Q'.colLen 0
  let m := Q.colLen 0
  let g := column t.val.P 1
  have hf : t.val.P.shape.colLen 0 = m + 1 := by rw [t.property.2.1, r.left]
  have hs (hg : k+1 = g.length) :
      g.getD (g.length-1) .dot = .c ↔ encode t k 1 = 2 := by
    have hl : k < t.val.P.shape.colLen 1 := by
      simpa [g] using (show k < g.length from by omega)
    rw [← hg, Nat.add_sub_cancel, column_getD hl, read_left, left_c]
  dsimp only
  rw [column_getD (j := 0) (by omega), read_left, left_d]
  constructor
  · rintro ⟨he, hc, hd⟩
    exact ⟨hr,hd,(hs he).mp hc⟩
  · rintro ⟨_, hd, hc⟩
    have he : k + 1 = g.length := by
      rw [column_length, t.property.2.1, second_height r t hc]
    exact ⟨he,(hs he).mpr hc,hd⟩

private theorem prev_test (r : Rel P Q P' Q') (t : PBPSet .C P' Q') :
    let k := Q'.colLen 0
    let f := column t.val.P 0
    (0 < k ∧ f.getD (k-1) .dot = .r) ↔ prev (encode t) k 0 = 1 := by
  dsimp only
  by_cases hk : Q'.colLen 0 = 0
  · simp [prev, hk]
  have hf : Q'.colLen 0 - 1 < t.val.P.shape.colLen 0 := by
    rw [t.property.2.1, r.left]
    have := r.le
    have := r.right
    omega
  rw [column_getD hf, read_left, left_r, prev, ite_eq_right hk, and_iff_right (Nat.pos_of_ne_zero hk)]

/-- In particular, the assertion at line 1032 is always satisfied. -/
theorem valid_length (r : Rel P Q P' Q') (t : PBPSet .C P' Q') :
    (column t.val.Q 0).length + 2 ≤ (column t.val.P 0).length := by
  rw [column_length, column_length, t.property.2.1, t.property.2.2, r.left]
  have := r.le
  have := r.right
  omega

theorem wordsC_eq (r : Rel P Q P' Q') (t : PBPSet .C P' Q') :
    let u := (shapeShiftCEquiv r).symm t
    (column u.val.P 0, column u.val.P 1, column u.val.Q 0) =
      wordsC (column t.val.P 0) (column t.val.P 1) (column t.val.Q 0) := by
  let k := Q'.colLen 0
  let m := Q.colLen 0
  have hm : k < m := lt_of_lt_of_le (Nat.lt_of_succ_le r.right.le) r.le
  have hf : t.val.P.shape.colLen 0 = m + 1 := by rw [t.property.2.1, r.left]
  have lf : (column t.val.P 0).length = m + 1 := by rw [column_length, hf]
  have lh : (column t.val.Q 0).length = k := by rw [column_length, t.property.2.2]
  have hp : (column t.val.P 0).getD (m+1-2) .dot = .c ↔ encode t (m-1) 0 = 2 := by
    rw [show m+1-2 = m-1 by omega, column_getD (by omega), read_left, left_c]
  have hz : (m+1-k-2) = m-k-1 := by omega
  have hz' : m-k-1+1 = m-k := by omega
  have hv := prev_test r t
  obtain ⟨hp',hn⟩ := penult_range r t
  dsimp only
  rw [first_left r t, second_left r t, first_right r t, wordsC]
  dsimp only
  simp only [lf, lh, hp, hz, hz', Nat.add_sub_cancel, k, m] at *
  rcases hp' with hr | hc
  · have ha := adjacent_iff r t hr
    dsimp only at ha
    have hf' : (column t.val.P 0).getD (Q.colLen 0) .dot =
        leftColor (encode t (Q.colLen 0) 0) := by
      rw [column_getD (by omega), read_left]
    simp only [ha]
    simp only [hf']
    by_cases he : exceptional (encode t) (Q'.colLen 0) (Q.colLen 0)
    · simp [hr, he, oldLast, leftColor]
    · simp [hr, he, oldLast, hn]
  · have he : ¬ exceptional (encode t) (Q'.colLen 0) (Q.colLen 0) := by
      simp [exceptional, hc]
    simp only [hv]
    by_cases hv' : prev (encode t) (Q'.colLen 0) 0 = 1 <;>
      simp [hc, he, hv', oldLast, leftColor]

/-- The list operation agrees with the inverse on all columns. -/
theorem twistC_symm (r : Rel P Q P' Q') (t : PBPSet .C P' Q') :
    read ((shapeShiftCEquiv r).symm t).val = twistC (read t.val) := by
  let u := (shapeShiftCEquiv r).symm t
  have hw := wordsC_eq r t
  dsimp only at hw
  unfold twistC read
  rw [← hw]
  apply Prod.ext <;> funext j
  · match j with
    | 0 | 1 => rfl
    | j+2 =>
      change column u.val.P (j+2) = column t.val.P (j+2)
      apply column_eq
      · rw [u.property.2.1, t.property.2.1, r.tailP (j+1)]
      intro i _
      rw [read_left t]
      rfl
  · match j with
    | 0 => rfl
    | j+1 =>
      change column u.val.Q (j+1) = column t.val.Q (j+1)
      apply column_eq
      · rw [u.property.2.2, t.property.2.2, r.tailQ j]
      intro i _
      simp [u, shapeShiftCEquiv_symm_Q]

variable {dp : DualPart} {w : PPSet}

theorem twistC_eq (hg : GoodParity dp .C) (hw : w ∈ selections dp .C)
    (hz : 0 ∈ w) (t : Paintings dp .C w) :
    read (undoCM (b := false) hg hw t).val = twistC (read t.val) := by
  unfold undoCM
  rw [dite_eq_left hz]
  exact twistC_symm (shapeShiftC_rel hg hw hz) t

/-- The branch of build_pbp_bijection at lines 1344–1351, before the
empty-selection or descent decision. -/
theorem undoCM_read {b : Bool} (hg : GoodParity dp (cmLabel b))
    (hw : w ∈ selections dp (cmLabel b)) (t : Paintings dp (cmLabel b) w) :
    read (undoCM hg hw t).val =
      if 0 ∈ w then (if b then twistM else twistC) (read t.val) else read t.val := by
  by_cases hz : 0 ∈ w
  · rw [ite_eq_left hz]
    cases b
    · exact twistC_eq hg hw hz t
    · exact twistM_eq hg hw hz t
  · rw [ite_eq_right hz, undoCM_of_absent hg hw hz]

private theorem width_bound {D E : YoungDiagram} {n : ℕ}
    (hn : max 1 (E.rowLen 0) ≤ n) (h : ∀ j, j ≠ 0 → D.colLen j = E.colLen j) :
    D.rowLen 0 ≤ n := by
  by_contra! he
  rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen,
    h n (by omega), ← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen] at he
  omega

/-- Canonical Python column tuples, with no empty words. -/
def packed (t : PBP) : List Word × List Word :=
  ((List.range (t.P.shape.rowLen 0)).map (column t.P),
   (List.range (t.Q.shape.rowLen 0)).map (column t.Q))

/-- The exact finite tuples after filtering all empty words. The routines
write two left slots for C, one for M, and one right slot in either case. -/
theorem undoCM_packed {b : Bool} (hg : GoodParity dp (cmLabel b))
    (hw : w ∈ selections dp (cmLabel b)) (hz : 0 ∈ w)
    (t : Paintings dp (cmLabel b) w) :
    let out := (if b then twistM else twistC) (read t.val)
    packed (undoCM hg hw t).val =
      (reg (max (if b then 1 else 2) (t.val.P.shape.rowLen 0)) out.1,
       reg (max 1 (t.val.Q.shape.rowLen 0)) out.2) := by
  let u := undoCM hg hw t
  have eq : read u.val = (if b then twistM else twistC) (read t.val) := by
    rw [undoCM_read, ite_eq_left hz]
  have tail (j : ℕ) (hj : j ≠ 0) :
      u.val.P.shape.colLen j = t.val.P.shape.colLen j ∧
      u.val.Q.shape.colLen j = t.val.Q.shape.colLen j := by
    rw [u.property.2.1, u.property.2.2, t.property.2.1, t.property.2.2]
    have e := shapes_pair_congr dp (cmLabel b) (u := w.erase 0) (v := w) (k := j)
      (by simp [hj])
    cases b <;> exact e
  have hl := width_bound (D := u.val.P.shape) (E := t.val.P.shape)
    (n := max (if b then 1 else 2) (t.val.P.shape.rowLen 0))
    (by split <;> omega) (fun j hj ↦ (tail j hj).1)
  have hr := width_bound (D := u.val.Q.shape) (E := t.val.Q.shape)
    (le_refl _) (fun j hj ↦ (tail j hj).2)
  dsimp only
  rw [← eq]
  exact Prod.ext (reg_eq _ _ hl).symm (reg_eq _ _ hr).symm

end BMSZ.Counting.LegacyTwist

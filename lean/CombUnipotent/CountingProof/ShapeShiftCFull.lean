import CombUnipotent.CountingProof.ShapeShiftC

/-!
# Lemma 10.3, type C

Set k = old left height - 1 and m = old right height. These are the
zero-based bottom row indices of the old and new left columns.
The four cases are expressed via the left array of ShapeShiftC.gridEquiv.
The right paint is reconstructed from the common dots on the new right shape.
-/

namespace ShapeShiftC

variable {P Q P' Q' : YoungDiagram} {p : Grid} {k m : ℕ}

private theorem V.trans {x y z : ℕ} (a : V x y) (b : V y z) : V x z := by
  unfold V at *
  omega

private theorem H.trans {x y z : ℕ} (a : H x y) (b : H y z) : H x z := by
  unfold H at *
  omega

/-- Replace the first column and the possible exceptional cell of the second. -/
def patch (p : Grid) (k : ℕ) (f : ℕ → ℕ) (w : ℕ) : Grid := fun i j ↦
  if j = 0 then f i else if j = 1 ∧ i = k then w else p i j

private theorem patch_valid (h : Valid P Q p) (f : ℕ → ℕ) (w : ℕ)
    (hP : ∀ j, P'.colLen (j + 1) = P.colLen (j + 1))
    (hQ : ∀ j, Q'.colLen (j + 1) = Q.colLen (j + 1))
    (hp : P.colLen 1 ≤ k + 1) (hq : Q'.colLen 1 ≤ k)
    (hf : ∀ i, f i ≤ 4 ∧ (f i = 4 ↔ P'.colLen 0 ≤ i) ∧ (f i = 0 → i < Q'.colLen 0))
    (hd : ∀ i, i < k → p i 0 = 0 → f i = 0)
    (hv : ∀ i l, i < l → V (f i) (f l))
    (hh : ∀ i, i < k → H (f i) (p i 1))
    (hb : H (f k) w)
    (hw : 0 < w ∧ w ≤ 4 ∧ (w = 4 ↔ p k 1 = 4))
    (hwv : ∀ i, i < k → V (p i 1) w)
    (hwh : H w (p k 2)) : Valid P' Q' (patch p k f w) := by
  have h1 (i : ℕ) (hi : k < i) : p i 1 = 4 := (h.outside i 1).mpr (by omega)
  have hh1 (i : ℕ) : H (f i) (patch p k f w i 1) := by
    rcases lt_trichotomy i k with hi | rfl | hi
    · simpa [patch, hi.ne] using hh i hi
    · simpa [patch] using hb
    · simp [patch, hi.ne', h1 i hi, H, (hf i).1]
  have hh2 (i l : ℕ) (hl : 1 < l) : H (patch p k f w i 1) (p i l) := by
    by_cases hi : i = k
    · subst i
      simp only [patch, one_ne_zero, ↓reduceIte, and_self]
      rcases (show 2 ≤ l from hl).eq_or_lt with rfl | ht
      · exact hwh
      · exact hwh.trans (h.horiz k 2 l ht)
    · simpa [patch, hi] using h.horiz i 1 l hl
  constructor
  · intro i j
    unfold patch
    split_ifs
    · exact (hf i).1
    · exact hw.2.1
    · exact h.bound _ _
  · intro i j
    cases j with
    | zero => exact (hf i).2.1
    | succ j =>
      rw [hP]
      simp only [patch, Nat.succ_ne_zero, ↓reduceIte]
      split
      · next ha =>
          obtain ⟨hj, rfl⟩ := ha
          rw [hj, hw.2.2, h.outside]
      · exact h.outside _ _
  · intro i j
    cases j with
    | zero => exact (hf i).2.2
    | succ j =>
      rw [hQ]
      simp only [patch, Nat.succ_ne_zero, ↓reduceIte]
      split
      · omega
      · exact h.dot _ _
  · intro i j hi
    cases j with
    | zero =>
      change i < Q'.colLen 1 at hi
      apply hd i (by omega)
      rw [hQ] at hi
      exact h.forced _ _ hi
    | succ j =>
      rw [hQ] at hi
      have hlt : i < k := hi.trans_le ((Q.colLen_anti 1 _ (by omega)).trans (by
        rw [← hQ 0]; exact hq))
      simpa [patch, hlt.ne] using h.forced i (j + 1) hi
  · intro i l j hil
    by_cases hj : j = 0
    · subst j; exact hv i l hil
    by_cases hj1 : j = 1
    · subst j
      by_cases hl : l = k
      · subst l
        simpa [patch, hil.ne] using hwv i hil
      by_cases hi : i = k
      · subst i
        simp [patch, hl, h1 l hil, V, hw.2.1]
      simpa [patch, hi, hl] using h.vert i l 1 hil
    simpa [patch, hj, hj1] using h.vert i l j hil
  · intro i j l hjl
    rcases l with _ | _ | l
    · omega
    · have : j = 0 := by omega
      subst j; exact hh1 i
    · rcases j with _ | _ | j
      · exact (hh1 i).trans (hh2 i (l + 2) (by omega))
      · exact hh2 i (l + 2) (by omega)
      · simpa [patch] using h.horiz i (j + 2) (l + 2) hjl

/-- Read the cell above row k, with a zero boundary at the top. -/
def prev (p : Grid) (k j : ℕ) : ℕ := if k = 0 then 0 else p (k - 1) j

private theorem prev_vert (h : Valid P Q p) (k j : ℕ) : V (prev p k j) (p k j) := by
  unfold prev
  split
  · simp [V]
  · exact h.vert _ _ _ (by omega)

private theorem prev_horiz (h : Valid P Q p) (k : ℕ) : H (prev p k 0) (prev p k 1) := by
  unfold prev
  split
  · simp [H]
  · exact h.horiz _ 0 1 (by decide)

/-- The long column ends in cd in cases (a.1) and (b.2). -/
def penult (p : Grid) (k : ℕ) : ℕ :=
  if prev p k 0 = 2 ∨ p k 0 = 0 ∧ p k 1 ≠ 1 then 2 else 1

def last (p : Grid) (k : ℕ) : ℕ := if p k 0 = 0 then 3 else p k 0

def upCol (p : Grid) (k m i : ℕ) : ℕ :=
  if i < k then (if p i 0 = 2 then 1 else p i 0)
  else if i + 1 < m then 1 else if i < m then penult p k
  else if i = m then last p k else 4

/-- A second-column r at row k forces a dot on its left, exactly case (b.1). -/
def up (p : Grid) (k m : ℕ) : Grid :=
  patch p k (upCol p k m) (if p k 1 = 1 then 2 else p k 1)

/-- Recognize the image of case (b.1) by the terminal rd and the adjacent c. -/
def exceptional (p : Grid) (k m : ℕ) : Prop :=
  p (m - 1) 0 = 1 ∧ p m 0 = 3 ∧ p k 1 = 2

open Classical in
noncomputable def oldLast (p : Grid) (k m : ℕ) : ℕ :=
  if p (m - 1) 0 = 2 then (if prev p k 0 = 1 then 3 else 0)
  else if exceptional p k m then 0 else p m 0

noncomputable def downCol (p : Grid) (k m i : ℕ) : ℕ :=
  if i < k then (if i + 1 = k ∧ p (m - 1) 0 = 2 ∧ p i 0 = 1 then 2 else p i 0)
  else if i = k then oldLast p k m else 4

open Classical in
noncomputable def down (p : Grid) (k m : ℕ) : Grid :=
  patch p k (downCol p k m) (if exceptional p k m then 1 else p k 1)

private theorem source (h : Valid P Q p) (ha : P.colLen 0 = k + 1) (hb : Q.colLen 1 ≤ k) :
    p k 0 ≤ 3 ∧ prev p k 0 ≤ 2 ∧ 1 ≤ p k 1 ∧ p k 1 ≤ 4 ∧
    (p k 1 = 1 → p k 0 = 0) ∧ (prev p k 0 = 2 → p k 0 = 3) ∧
    (p k 0 = 0 → prev p k 0 = 0) ∧ (p k 0 = 3 → p k 1 ≠ 2) := by
  have := h.outside k 0
  have := h.bound k 0
  have := h.bound k 1
  have := h.dot k 1
  have := h.horiz k 0 1 (by decide)
  have := prev_vert h k 0
  unfold H V at *
  omega

private theorem source_prev (h : Valid P Q p) (ha : P.colLen 0 = k + 1) (i : ℕ) (hi : i < k) :
    p i 0 ≤ 2 ∧ (p i 0 = 2 → i + 1 = k ∧ prev p k 0 = 2) := by
  have := h.bound k 0
  have := h.outside k 0
  have := h.vert i k 0 hi
  have := prev_vert h k 0
  unfold V at *
  by_cases he : i + 1 = k
  · have hh : prev p k 0 = p i 0 := by simp [prev, ← he]
    omega
  · have hh := h.vert i (k - 1) 0 (by omega)
    unfold prev V at *
    split_ifs at * <;> omega

private theorem up_valid (h : Valid P Q p) (r : Rel P Q P' Q')
    (ha : P.colLen 0 = k + 1) (hb : Q.colLen 0 = m) : Valid P' Q' (up p k m) := by
  have hkm : k < m := by have := r.le; omega
  have ht : Q'.colLen 0 = k := by have := r.right; omega
  have hq : Q.colLen 1 ≤ k := by rw [← r.tailQ 0, ← ht]; exact Q'.colLen_anti _ _ (by decide)
  have hp : P'.colLen 0 = m + 1 := r.left.trans (by rw [hb])
  obtain ⟨hy, hx, hz, hz', hyz, hxy, hyx, hzy⟩ := source h ha hq
  have a : 1 ≤ penult p k ∧ penult p k ≤ 2 := by unfold penult; split <;> omega
  have b : 1 ≤ last p k ∧ last p k ≤ 3 := by unfold last; split <;> omega
  have ab : V (penult p k) (last p k) := by unfold V penult last; split_ifs <;> omega
  apply patch_valid h _ _ r.tailP r.tailQ ((P.colLen_anti 0 1 (by decide)).trans ha.le)
    ((Q'.colLen_anti 0 1 (by decide)).trans ht.le)
  · intro i
    unfold upCol
    by_cases hi : i < k
    · have := source_prev h ha i hi
      rw [if_pos hi]
      split <;> omega
    · rw [if_neg hi]; split_ifs <;> (try simp) <;> omega
  · intro i hi hd
    simp [upCol, hi, hd]
  · intro i l hil
    have hu (i) (hi : i < k) : upCol p k m i ≤ 1 := by
      have := source_prev h ha i hi
      rw [upCol, if_pos hi]
      split <;> omega
    by_cases hl : l < k
    · have := h.vert i l 0 hil
      have := source_prev h ha l hl
      rw [upCol, upCol, if_pos hl, if_pos (hil.trans hl)]
      unfold V at *
      split_ifs <;> omega
    by_cases hi : i < k
    · have := hu i hi
      rw [upCol.eq_def p k m l, if_neg hl]
      unfold V
      split_ifs <;> omega
    rw [upCol, upCol, if_neg hi, if_neg hl]
    unfold V at *
    split_ifs <;> omega
  · intro i hi
    have := h.horiz i 0 1 (by decide)
    rw [upCol, if_pos hi]
    unfold H at *
    split <;> omega
  · rw [upCol, if_neg (lt_irrefl _), if_pos hkm]
    unfold H
    split_ifs <;> omega
  · split <;> omega
  · intro i hi
    have := h.vert i k 1 hi
    unfold V at *
    split <;> omega
  · have := h.horiz k 1 2 (by decide)
    unfold H at *
    split <;> omega

private theorem target (h : Valid P' Q' p) (hk : k < m)
    (ha : P'.colLen 0 = m + 1) (hb : Q'.colLen 0 = k) :
    1 ≤ p (m - 1) 0 ∧ p (m - 1) 0 ≤ 2 ∧ 1 ≤ p m 0 ∧ p m 0 ≤ 3 ∧
    (p (m - 1) 0 = 2 → p m 0 = 3) ∧ prev p k 0 ≤ 1 ∧ 2 ≤ p k 1 ∧ p k 1 ≤ 4 ∧
    (prev p k 0 = 1 → 3 ≤ p k 1) ∧ (∀ i, i + 1 < m → p i 0 ≤ 1) := by
  have h1 := h.dot (m - 1) 0
  have h2 := h.dot m 0
  have h3 := h.bound m 0
  have h4 := h.outside m 0
  have h5 := h.vert (m - 1) m 0 (by omega)
  have h6 : ∀ i, i + 1 < m → p i 0 ≤ 1 := by
    intro i hi
    have := h.vert i (m - 1) 0 (by omega)
    unfold V at *
    omega
  have h7 : prev p k 0 ≤ 1 := by
    unfold prev
    split
    · decide
    · exact h6 _ (by omega)
  have := h.dot k 0
  have := h.horiz k 0 1 (by decide)
  have := h.bound k 1
  have := prev_horiz h k
  have := prev_vert h k 1
  unfold V H at *
  exact ⟨by omega, by omega, by omega, by omega, by omega, h7, by omega,
    by omega, by omega, h6⟩

private theorem down_valid (h : Valid P' Q' p) (r : Rel P Q P' Q')
    (ha : P.colLen 0 = k + 1) (hb : Q.colLen 0 = m) : Valid P Q (down p k m) := by
  have hkm : k < m := by have := r.le; omega
  have ht : Q'.colLen 0 = k := by have := r.right; omega
  have hq : Q.colLen 1 ≤ k := by rw [← r.tailQ 0, ← ht]; exact Q'.colLen_anti _ _ (by decide)
  have hp : P'.colLen 0 = m + 1 := r.left.trans (by rw [hb])
  have hp1 : P'.colLen 1 ≤ k + 1 := by
    rw [r.tailP 0, ← ha]; exact P.colLen_anti _ _ (by decide)
  obtain ⟨ha1, ha2, hb1, hb2, hab, hx, hz, hz', hxz, hs⟩ := target h hkm hp ht
  have hb' : oldLast p k m ≤ 3 := by unfold oldLast; split_ifs <;> omega
  apply patch_valid h _ _ (fun j ↦ (r.tailP j).symm) (fun j ↦ (r.tailQ j).symm) hp1 hq
  · intro i
    unfold downCol
    by_cases hi : i < k
    · have := hs i (by omega)
      rw [if_pos hi]
      split <;> omega
    · rw [if_neg hi]; split <;> (try simp) <;> omega
  · intro i hi hd
    simp [downCol, hi, hd]
  · intro i l hil
    by_cases hl : l < k
    · have := h.vert i l 0 hil
      have := hs l (by omega)
      rw [downCol, downCol, if_pos hl, if_pos (hil.trans hl)]
      unfold V at *
      split_ifs <;> omega
    by_cases hi : i < k
    · have hi' := hs i (by omega)
      have hi'' : p i 0 ≤ prev p k 0 := by
        rw [prev, if_neg (by omega)]
        rcases (show i ≤ k - 1 by omega).eq_or_lt with he | he
        · rw [he]
        · exact (h.vert _ _ _ he).1
      rw [downCol, downCol, if_neg hl, if_pos hi]
      unfold V oldLast exceptional
      split_ifs <;> omega
    rw [downCol, downCol, if_neg hi, if_neg hl]
    unfold V
    split_ifs <;> omega
  · intro i hi
    have := h.horiz i 0 1 (by decide)
    rw [downCol, if_pos hi]
    unfold H at *
    split <;> omega
  · rw [downCol, if_neg (lt_irrefl _), if_pos rfl]
    unfold H oldLast exceptional
    split_ifs <;> (try simp) <;> omega
  · unfold exceptional
    split <;> omega
  · intro i hi
    have := h.vert i k 1 hi
    unfold V at *
    unfold exceptional
    split <;> omega
  · have := h.horiz k 1 2 (by decide)
    unfold H at *
    unfold exceptional
    split <;> omega

private theorem up_penult (h : k < m) : up p k m (m - 1) 0 = penult p k := by
  change upCol p k m (m - 1) = _
  rw [upCol, if_neg (by omega), if_neg (by omega), if_pos (by omega)]

private theorem up_last (h : k < m) : up p k m m 0 = last p k := by
  change upCol p k m m = _
  rw [upCol, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

private theorem up_prev : prev (up p k m) k 0 = if prev p k 0 = 2 then 1 else prev p k 0 := by
  by_cases h : k = 0
  · simp [prev, h]
  · simp [prev, h, up, patch, upCol, show k - 1 < k by omega]

private theorem up_second : up p k m k 1 = if p k 1 = 1 then 2 else p k 1 := by
  simp [up, patch]

private theorem down_prev :
    prev (down p k m) k 0 =
      if p (m - 1) 0 = 2 ∧ prev p k 0 = 1 then 2 else prev p k 0 := by
  by_cases h : k = 0
  · simp [prev, h]
  · simp [prev, h, down, patch, downCol, show k - 1 < k by omega, show k - 1 + 1 = k by omega]

private theorem down_last : down p k m k 0 = oldLast p k m := by
  simp [down, patch, downCol]

open Classical in
private theorem down_second : down p k m k 1 = if exceptional p k m then 1 else p k 1 := by
  simp [down, patch]

private theorem down_up (h : Valid P Q p) (r : Rel P Q P' Q')
    (ha : P.colLen 0 = k + 1) (hb : Q.colLen 0 = m) : down (up p k m) k m = p := by
  have hkm : k < m := by have := r.le; omega
  have ht : Q'.colLen 0 = k := by have := r.right; omega
  have hq : Q.colLen 1 ≤ k := by rw [← r.tailQ 0, ← ht]; exact Q'.colLen_anti _ _ (by decide)
  obtain ⟨hy, hx, hz, hz', hyz, hxy, hyx, hzy⟩ := source h ha hq
  have he : exceptional (up p k m) k m ↔ p k 1 = 1 := by
    rw [exceptional, up_penult hkm, up_last hkm, up_second]
    unfold penult last
    split_ifs <;> (try simp) <;> omega
  funext i j
  by_cases hj : j = 0
  · subst j
    rcases lt_trichotomy i k with hi | rfl | hi
    · change downCol (up p k m) k m i = _
      rw [downCol, if_pos hi, up_penult hkm]
      have hs := source_prev h ha i hi
      have hi' : up p k m i 0 = if p i 0 = 2 then 1 else p i 0 := by
        simp [up, patch, upCol, hi]
      have hh : i + 1 = k → prev p k 0 = p i 0 := by
        intro hh; simp [prev, ← hh]
      have ho : p i 0 ≤ p k 0 := (h.vert _ _ 0 hi).1
      rw [hi']
      unfold penult
      split_ifs <;> omega
    · rw [down_last, oldLast, up_penult hkm, up_prev, up_last hkm]
      simp only [he]
      unfold penult last
      split_ifs <;> omega
    · change downCol (up p k m) k m i = _
      rw [downCol, if_neg (by omega), if_neg hi.ne', (h.outside i 0).mpr (by omega)]
  by_cases hs : j = 1 ∧ i = k
  · obtain ⟨rfl, rfl⟩ := hs
    rw [down_second, up_second]
    simp only [he]
    split_ifs <;> omega
  · simp [down, up, patch, hj, hs]

private theorem up_down (h : Valid P' Q' p) (r : Rel P Q P' Q')
    (ha : P.colLen 0 = k + 1) (hb : Q.colLen 0 = m) : up (down p k m) k m = p := by
  have hkm : k < m := by have := r.le; omega
  have ht : Q'.colLen 0 = k := by have := r.right; omega
  have hp : P'.colLen 0 = m + 1 := r.left.trans (by rw [hb])
  obtain ⟨ha1, ha2, hb1, hb2, hab, hx, hz, hz', hxz, hs⟩ := target h hkm hp ht
  have hpen : penult (down p k m) k = p (m - 1) 0 := by
    rw [penult, down_prev, down_last, down_second]
    unfold oldLast exceptional
    split_ifs <;> omega
  have hend : last (down p k m) k = p m 0 := by
    rw [last, down_last]
    unfold oldLast exceptional
    split_ifs <;> omega
  funext i j
  by_cases hj : j = 0
  · subst j
    change upCol (down p k m) k m i = _
    by_cases hi : i < k
    · rw [upCol, if_pos hi]
      have hh := hs i (by omega)
      change (if downCol p k m i = 2 then 1 else downCol p k m i) = _
      rw [downCol, if_pos hi]
      split_ifs <;> omega
    rw [upCol, if_neg hi, hpen, hend]
    split_ifs
    · have := hs i (by omega)
      have := h.dot i 0
      omega
    · congr 1; omega
    · next he => rw [he]
    · exact ((h.outside i 0).mpr (by omega)).symm
  by_cases hj' : j = 1 ∧ i = k
  · obtain ⟨rfl, rfl⟩ := hj'
    rw [up_second, down_second]
    unfold exceptional
    split_ifs <;> omega
  · simp [down, up, patch, hj, hj']


/-- The explicit two-way transport of the encoded arrays. -/
noncomputable def shift (r : Rel P Q P' Q') :
    {p : Grid // Valid P Q p} ≃ {p : Grid // Valid P' Q' p} where
  toFun p := ⟨up p.val (Q'.colLen 0) (Q.colLen 0), up_valid p.property r r.right.symm rfl⟩
  invFun p := ⟨down p.val (Q'.colLen 0) (Q.colLen 0), down_valid p.property r r.right.symm rfl⟩
  left_inv p := Subtype.ext (down_up p.property r r.right.symm rfl)
  right_inv p := Subtype.ext (up_down p.property r r.right.symm rfl)

end ShapeShiftC

open ShapeShiftC

variable {P Q P' Q' : YoungDiagram}

/-- BMSZb Lemma 10.3, type C, at the level of the two pairs of shapes. -/
noncomputable def shapeShiftCEquiv (r : ShapeShiftC.Rel P Q P' Q') :
    PBPSet .C P Q ≃ PBPSet .C P' Q' :=
  (gridEquiv P Q).trans ((shift r).trans (gridEquiv P' Q').symm)

theorem card_PBPSet_C_shapeShift (r : ShapeShiftC.Rel P Q P' Q') :
    Fintype.card (PBPSet .C P Q) = Fintype.card (PBPSet .C P' Q') :=
  Fintype.card_congr (shapeShiftCEquiv r)

namespace ShapeShiftC

theorem read_left (t : PBPSet .C P Q) (i j : ℕ) :
    t.val.P.paint i j = leftColor (encode t i j) :=
  (congrArg (fun s : PBPSet .C P Q ↦ s.val.P.paint i j) (decode_encode t)).symm

theorem read_right (t : PBPSet .C P Q) (i j : ℕ) :
    t.val.Q.paint i j = rightColor Q (encode t) i j :=
  (congrArg (fun s : PBPSet .C P Q ↦ s.val.Q.paint i j) (decode_encode t)).symm

private theorem encode_r (t : PBPSet .C P Q) (i j : ℕ) :
    encode t i j = 1 ↔ t.val.P.paint i j = .r := by
  rw [read_left]
  have := (encode_valid t).bound i j
  have : encode t i j = 0 ∨ encode t i j = 1 ∨ encode t i j = 2 ∨
      encode t i j = 3 ∨ encode t i j = 4 := by omega
  rcases this with h | h | h | h | h <;> rw [h] <;> decide

end ShapeShiftC

/-- Left paint, including the exceptional cell in the second column. -/
theorem shapeShiftCEquiv_P (r : ShapeShiftC.Rel P Q P' Q') (t : PBPSet .C P Q) (i j : ℕ) :
    (shapeShiftCEquiv r t).val.P.paint i j =
      leftColor (up (encode t) (Q'.colLen 0) (Q.colLen 0) i j) := rfl

/-- The r in case (b.1) forces a dot on its left. It becomes c. -/
theorem shapeShiftCEquiv_b1 (r : ShapeShiftC.Rel P Q P' Q') (t : PBPSet .C P Q)
    (h : t.val.P.paint (Q'.colLen 0) 1 = .r) :
    t.val.P.paint (Q'.colLen 0) 0 = .dot ∧
      (shapeShiftCEquiv r t).val.P.paint (Q'.colLen 0) 1 = .c := by
  have hq : Q.colLen 1 ≤ Q'.colLen 0 := by
    rw [← r.tailQ 0]
    exact Q'.colLen_anti _ _ (by decide)
  obtain ⟨_, _, _, _, hdot, _⟩ := source (encode_valid t) r.right.symm hq
  have hr := (encode_r t _ _).mpr h
  rw [read_left, hdot hr, shapeShiftCEquiv_P, up_second, if_pos hr]
  exact ⟨rfl, rfl⟩

/-- Forward right paint is the restriction to the shorter shape, with
the required dot padding *outside* that shape. -/
theorem shapeShiftCEquiv_Q (r : ShapeShiftC.Rel P Q P' Q') (t : PBPSet .C P Q) (i j : ℕ) :
    (shapeShiftCEquiv r t).val.Q.paint i j =
      if i < Q'.colLen j then t.val.Q.paint i j else .dot := by
  change rightColor Q' (up (encode t) (Q'.colLen 0) (Q.colLen 0)) i j = _
  rw [read_right, rightColor, rightColor]
  by_cases hi : i < Q'.colLen j
  · have hq : i < Q.colLen j := by
      cases j with
      | zero => have := r.le; have := r.right; omega
      | succ j => rwa [← r.tailQ]
    have hlt := hi.trans_le (Q'.colLen_anti 0 _ (Nat.zero_le _))
    simp only [hi, hq, true_and, ↓reduceIte]
    cases j with
    | zero =>
      change (if upCol (encode t) (Q'.colLen 0) (Q.colLen 0) i ≠ 0 then _ else _) = _
      rw [upCol, if_pos hlt]
      split_ifs <;> first | rfl | omega
    | succ j => simp [up, patch, hlt.ne]
  · rw [if_neg hi, if_neg (fun h ↦ hi h.1)]

/-- Right paint in the inverse. The first restored cell is a dot precisely
when the short column of P ends in a dot. All other restored cells are s. -/
theorem shapeShiftCEquiv_symm_Q (r : ShapeShiftC.Rel P Q P' Q') (t : PBPSet .C P' Q')
    (i j : ℕ) :
    ((shapeShiftCEquiv r).symm t).val.Q.paint i j =
      if j = 0 ∧ Q'.colLen 0 ≤ i ∧ i < Q.colLen 0 then
        if i = Q'.colLen 0 ∧ oldLast (encode t) (Q'.colLen 0) (Q.colLen 0) = 0
        then .dot else .s
      else t.val.Q.paint i j := by
  have hs := shapeShiftCEquiv_Q r ((shapeShiftCEquiv r).symm t) i j
  rw [Equiv.apply_symm_apply] at hs
  by_cases hi : i < Q'.colLen j
  · rw [if_pos hi] at hs
    rw [if_neg (by rintro ⟨rfl, h, _⟩; omega)]
    exact hs.symm
  rw [if_neg hi] at hs
  by_cases hq : i < Q.colLen j
  · cases j with
    | succ j => rw [r.tailQ] at hi; contradiction
    | zero =>
      change rightColor Q (down (encode t) (Q'.colLen 0) (Q.colLen 0)) i 0 = _
      rw [if_pos ⟨rfl, not_lt.mp hi, hq⟩, rightColor]
      simp only [hq, true_and, down, patch, ↓reduceIte, downCol, hi]
      split_ifs <;> first | rfl | omega
  · have ho := ((shapeShiftCEquiv r).symm t).val.Q.paint_outside i j (by
      rw [((shapeShiftCEquiv r).symm t).prop.2.2, YoungDiagram.mem_iff_lt_colLen]
      exact hq)
    rw [if_neg (by rintro ⟨rfl, _, h⟩; exact hq h), ho, hs]

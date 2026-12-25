import CombUnipotent.CountingProof.Basic

/-!
# Type C paintings as arrays

In type C the right paint is forced by the common dots and the right shape.
Encode the left paint by 0,1,2,3 for dot,r,c,d and 4 outside the diagram.
The sentinel distinguishes a missing box from a dot. The equivalence below
allows the two shapes to vary independently in the proof of Lemma 10.3.
-/

namespace ShapeShiftC

open YoungDiagram

/-- Shape assumptions for the first primitive pair in BMSZb §10.2. -/
structure Rel (P Q P' Q' : YoungDiagram) : Prop where
  pos : 0 < P.colLen 0
  le : P.colLen 0 ≤ Q.colLen 0
  left : P'.colLen 0 = Q.colLen 0 + 1
  right : Q'.colLen 0 + 1 = P.colLen 0
  tailP : ∀ j, P'.colLen (j + 1) = P.colLen (j + 1)
  tailQ : ∀ j, Q'.colLen (j + 1) = Q.colLen (j + 1)

abbrev Grid := ℕ → ℕ → ℕ

/-- Vertical order with no repeated c or d. -/
def V (x y : ℕ) : Prop := x ≤ y ∧ (x = 2 → y ≠ 2) ∧ (x = 3 → y ≠ 3)

/-- Horizontal order with no repeated r. -/
def H (x y : ℕ) : Prop := x ≤ y ∧ (x = 1 → y ≠ 1)

/-- The two dot conditions say exactly that the right shape differs from
the dots by at most one box in each row. -/
structure Valid (P Q : YoungDiagram) (p : Grid) : Prop where
  bound : ∀ i j, p i j ≤ 4
  outside : ∀ i j, p i j = 4 ↔ P.colLen j ≤ i
  dot : ∀ i j, p i j = 0 → i < Q.colLen j
  forced : ∀ i j, i < Q.colLen (j + 1) → p i j = 0
  vert : ∀ i l j, i < l → V (p i j) (p l j)
  horiz : ∀ i j l, j < l → H (p i j) (p i l)

variable {P Q : YoungDiagram} {p : Grid}

/-- Read the left diagram, guarding the shape before reading any symbol. -/
def encode (t : PBPSet .C P Q) : Grid := fun i j ↦
  if i < P.colLen j then (t.val.P.paint i j).layerOrd - 1 else 4

private theorem left_sym (t : PBPSet .C P Q) (i j : ℕ) :
    (t.val.P.paint i j).allowed .C .L := by
  by_cases h : (i, j) ∈ t.val.P.shape
  · have ha := t.val.sym_P i j h
    rwa [t.prop.1] at ha
  · rw [t.val.P.paint_outside i j h]
    decide

private theorem left_mem (t : PBPSet .C P Q) (i j : ℕ) :
    (i, j) ∈ t.val.P.shape ↔ i < P.colLen j := by rw [t.prop.2.1, mem_iff_lt_colLen]

private theorem right_mem (t : PBPSet .C P Q) (i j : ℕ) :
    (i, j) ∈ t.val.Q.shape ↔ i < Q.colLen j := by rw [t.prop.2.2, mem_iff_lt_colLen]

theorem encode_dot (t : PBPSet .C P Q) (i j : ℕ) :
    encode t i j = 0 ↔ (i, j) ∈ t.val.Q.shape ∧ t.val.Q.paint i j = .dot := by
  rw [← t.val.dot_match, left_mem, encode]
  have h := left_sym t i j
  cases ha : t.val.P.paint i j <;> simp [ha, DRCSymbol.allowed, DRCSymbol.layerOrd] at h ⊢
  all_goals split <;> decide

theorem encode_valid (t : PBPSet .C P Q) : Valid P Q (encode t) := by
  have hb (i j : ℕ) : (t.val.P.paint i j).layerOrd ≤ 4 := by
    cases t.val.P.paint i j <;> decide
  constructor
  · intro i j
    have := hb i j
    unfold encode
    split <;> omega
  · intro i j
    have := hb i j
    unfold encode
    split <;> omega
  · intro i j h
    exact (right_mem t i j).mp ((encode_dot t i j).mp h).1
  · intro i j h
    have h1 := (right_mem t i (j + 1)).mpr h
    have h0 := (right_mem t i j).mpr (h.trans_le (Q.colLen_anti _ _ (Nat.le_succ j)))
    refine (encode_dot t i j).mpr ⟨h0, ?_⟩
    by_contra hn
    have hs := t.val.Q_nonDot_eq_s_of_C t.prop.1 i j h0 hn
    have hs' : t.val.Q.paint i (j + 1) = .s := by
      apply t.val.Q_nonDot_eq_s_of_C t.prop.1 i _ h1
      intro he
      have hm := t.val.mono_Q i j i (j + 1) le_rfl (Nat.le_succ j) h1
      rw [hs, he] at hm
      exact absurd hm (by decide)
    exact Nat.ne_of_lt (Nat.lt_succ_self j)
      (t.val.row_s i .R .R j (j + 1) hs hs').2
  · intro i l j h
    unfold encode
    have := hb i j
    by_cases hl : l < P.colLen j
    · rw [if_pos (h.trans hl), if_pos hl]
      have hm := t.val.mono_P i j l j h.le le_rfl ((left_mem t l j).mpr hl)
      have hc := t.val.col_c_P j i l
      have hd := t.val.col_d_P j i l
      cases ha : t.val.P.paint i j <;> cases hb' : t.val.P.paint l j <;>
        simp [ha, hb', DRCSymbol.layerOrd, V, h.ne] at hc hd hm ⊢
    · rw [if_neg hl]
      unfold V
      split <;> omega
  · intro i j l h
    unfold encode
    have := hb i j
    by_cases hl : i < P.colLen l
    · rw [if_pos (hl.trans_le (P.colLen_anti _ _ h.le)), if_pos hl]
      have hm := t.val.mono_P i j i l le_rfl h.le ((left_mem t i l).mpr hl)
      have hr : t.val.P.paint i j = .r → t.val.P.paint i l ≠ .r :=
        fun a b ↦ h.ne (t.val.row_r i .L .L j l a b).2
      cases ha : t.val.P.paint i j <;> cases hb' : t.val.P.paint i l <;>
        simp [ha, hb', DRCSymbol.layerOrd, H] at hr hm ⊢
    · rw [if_neg hl]
      unfold H
      split <;> omega

def leftColor : ℕ → DRCSymbol
  | 1 => .r
  | 2 => .c
  | 3 => .d
  | _ => .dot

/-- The right paint is dot outside Q, dot on the common diagram, and s elsewhere. -/
def rightColor (Q : YoungDiagram) (p : Grid) (i j : ℕ) : DRCSymbol :=
  if i < Q.colLen j ∧ p i j ≠ 0 then .s else .dot

private theorem color_spec {x : ℕ} (h : x ≤ 4) :
    (leftColor x).allowed .C .L ∧
    (leftColor x = .dot ↔ x = 0 ∨ x = 4) ∧ (leftColor x = .r ↔ x = 1) ∧
    (leftColor x = .c ↔ x = 2) ∧ (leftColor x = .d ↔ x = 3) ∧
    (leftColor x).layerOrd = (if x = 0 ∨ x = 4 then 0 else x + 1) := by
  have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem Valid.weak (h : Valid P Q p) {i j l t : ℕ} (hi : i ≤ l) (hj : j ≤ t) :
    p i j ≤ p l t := by
  apply le_trans (b := p l j)
  · rcases hi.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (h.vert i l j hlt).1
  · rcases hj.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (h.horiz l j t hlt).1

private theorem Valid.rightUnique (h : Valid P Q p) {i j l : ℕ}
    (a : rightColor Q p i j = .s) (b : rightColor Q p i l = .s) : j = l := by
  simp [rightColor] at a b
  rcases lt_trichotomy j l with hlt | he | hlt
  · exact (a.2 (h.forced i j (b.1.trans_le (Q.colLen_anti _ _ hlt)))).elim
  · exact he
  · exact (b.2 (h.forced i l (a.1.trans_le (Q.colLen_anti _ _ hlt)))).elim

private theorem Valid.leftUnique (h : Valid P Q p) {i j l : ℕ}
    (a : leftColor (p i j) = .r) (b : leftColor (p i l) = .r) : j = l := by
  have ha := (color_spec (h.bound i j)).2.2.1.mp a
  have hb := (color_spec (h.bound i l)).2.2.1.mp b
  rcases lt_trichotomy j l with hlt | he | hlt
  · exact ((h.horiz i j l hlt).2 ha hb).elim
  · exact he
  · exact ((h.horiz i l j hlt).2 hb ha).elim

private theorem Valid.colUnique (h : Valid P Q p) {i l j : ℕ}
    (ha : p i j = 2 ∧ p l j = 2 ∨ p i j = 3 ∧ p l j = 3) : i = l := by
  rcases lt_trichotomy i l with hlt | he | hlt
  · have := h.vert i l j hlt
    unfold V at this
    omega
  · exact he
  · have := h.vert l i j hlt
    unfold V at this
    omega

/-- Reconstruct both painted diagrams with all shape and uniqueness checks. -/
def decode (h : Valid P Q p) : PBPSet .C P Q := by
  let A : PaintedYoungDiagram :=
    ⟨P, fun i j ↦ leftColor (p i j), by
      intro i j hmem
      change leftColor (p i j) = .dot
      rw [(h.outside i j).mpr (not_lt.mp (mt mem_iff_lt_colLen.mpr hmem))]
      rfl⟩
  let B : PaintedYoungDiagram :=
    ⟨Q, rightColor Q p, by
      intro i j hmem
      simp [rightColor, mt mem_iff_lt_colLen.mpr hmem]⟩
  have ns (i j) : A.paint i j ≠ .s := by
    have := (color_spec (h.bound i j)).1
    change leftColor (p i j) ≠ .s
    simp only [DRCSymbol.allowed] at this
    grind
  have nr (i j) : B.paint i j ≠ .r := by simp [B, rightColor]; split <;> decide
  refine ⟨⟨.C, A, B, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
  · exact fun i j _ ↦ (color_spec (h.bound i j)).1
  · intro i j _
    change (rightColor Q p i j).allowed .C .R
    unfold rightColor
    split <;> decide
  · intro i j
    change ((i, j) ∈ P ∧ leftColor (p i j) = .dot) ↔ ((i, j) ∈ Q ∧ rightColor Q p i j = .dot)
    rw [mem_iff_lt_colLen, mem_iff_lt_colLen, (color_spec (h.bound i j)).2.1]
    have := h.outside i j
    have := h.dot i j
    unfold rightColor
    split <;> simp <;> omega
  · intro i j l t hi hj hm
    change (leftColor (p i j)).layerOrd ≤ (leftColor (p l t)).layerOrd
    rw [(color_spec (h.bound i j)).2.2.2.2.2, (color_spec (h.bound l t)).2.2.2.2.2]
    have := h.weak hi hj
    have := (h.outside l t).not.mpr (not_le.mpr (mem_iff_lt_colLen.mp hm))
    split_ifs <;> omega
  · intro i j l t hi hj hm
    change (rightColor Q p i j).layerOrd ≤ (rightColor Q p l t).layerOrd
    have := h.weak hi hj
    have hl : l < Q.colLen t := mem_iff_lt_colLen.mp hm
    unfold rightColor
    split_ifs <;> simp only [DRCSymbol.layerOrd] <;> omega
  · intro i s t j l a b
    cases s <;> cases t
    · exact (ns i j a).elim
    · exact (ns i j a).elim
    · exact (ns i l b).elim
    · exact ⟨rfl, h.rightUnique a b⟩
  · intro i s t j l a b
    cases s <;> cases t
    · exact ⟨rfl, h.leftUnique a b⟩
    · exact (nr i l b).elim
    · exact (nr i j a).elim
    · exact (nr i j a).elim
  · exact fun j i l a b ↦ h.colUnique (j := j) <| Or.inl
      ⟨(color_spec (h.bound i j)).2.2.2.1.mp a, (color_spec (h.bound l j)).2.2.2.1.mp b⟩
  · intro j i l a
    simp [B, rightColor] at a
    split at a <;> contradiction
  · exact fun j i l a b ↦ h.colUnique (j := j) <| Or.inr
      ⟨(color_spec (h.bound i j)).2.2.2.2.1.mp a, (color_spec (h.bound l j)).2.2.2.2.1.mp b⟩
  · intro j i l a
    simp [B, rightColor] at a
    split at a <;> contradiction

theorem encode_decode (h : Valid P Q p) : encode (decode h) = p := by
  funext i j
  change (if i < P.colLen j then (leftColor (p i j)).layerOrd - 1 else 4) = p i j
  rw [(color_spec (h.bound i j)).2.2.2.2.2]
  have := h.outside i j
  split_ifs <;> omega

theorem decode_encode (t : PBPSet .C P Q) : decode (encode_valid t) = t := by
  apply Subtype.ext
  apply PBP.ext'' t.prop.1.symm
  · apply PaintedYoungDiagram.ext' t.prop.2.1.symm
    funext i j
    change leftColor (encode t i j) = t.val.P.paint i j
    rw [encode]
    split
    · have h := left_sym t i j
      cases ha : t.val.P.paint i j <;>
        simp [ha, DRCSymbol.allowed, DRCSymbol.layerOrd, leftColor] at h ⊢
    · exact (t.val.P.paint_outside i j (mt (left_mem t i j).mp ‹_›)).symm
  · apply PaintedYoungDiagram.ext' t.prop.2.2.symm
    funext i j
    change rightColor Q (encode t) i j = t.val.Q.paint i j
    by_cases hm : i < Q.colLen j
    · have hm' := (right_mem t i j).mpr hm
      by_cases hd : t.val.Q.paint i j = .dot
      · rw [rightColor, (encode_dot t i j).mpr ⟨hm', hd⟩, hd]
        simp
      · have hne : encode t i j ≠ 0 := fun h ↦ hd ((encode_dot t i j).mp h).2
        rw [rightColor, if_pos ⟨hm, hne⟩, t.val.Q_nonDot_eq_s_of_C t.prop.1 i j hm' hd]
    · rw [rightColor, if_neg (fun h ↦ hm h.1),
        t.val.Q.paint_outside i j (mt (right_mem t i j).mp hm)]

def gridEquiv (P Q : YoungDiagram) : PBPSet .C P Q ≃ {p : Grid // Valid P Q p} where
  toFun t := ⟨encode t, encode_valid t⟩
  invFun t := decode t.property
  left_inv := decode_encode
  right_inv t := Subtype.ext (encode_decode t.property)

end ShapeShiftC

open Classical

/-! ## Single-column editing helpers
These keep Q fixed and support the identity specialization.
The two-shape equivalence for Lemma 10.3 is in ShapeShiftCFull. -/

/-- Shape-shifted P paint for C type.
    `pPaint0 i` supplies the new value at `(i, 0)` when the caller wants
    the col-0 paint to differ from `τ.P.paint i 0`.  For `j ≥ 1`, the
    paint is copied from `τ.P`.
    The caller is responsible for the remaining cells and shape obligations. -/
noncomputable def shiftPaintP_C (τ : PBP) (pPaint0 : ℕ → DRCSymbol) :
    ℕ → ℕ → DRCSymbol := fun i j =>
  if j = 0 then pPaint0 i else τ.P.paint i j

/-- Shape-shifted Q paint for C type: unchanged from τ. -/
noncomputable def shiftPaintQ_C (τ : PBP) : ℕ → ℕ → DRCSymbol := τ.Q.paint

/-! ## Simp lemmas -/

theorem shiftPaintP_C_zero (τ : PBP) (pPaint0 : ℕ → DRCSymbol) (i : ℕ) :
    shiftPaintP_C τ pPaint0 i 0 = pPaint0 i := by
  simp [shiftPaintP_C]

theorem shiftPaintP_C_succ (τ : PBP) (pPaint0 : ℕ → DRCSymbol) (i j : ℕ) :
    shiftPaintP_C τ pPaint0 i (j + 1) = τ.P.paint i (j + 1) := by
  simp [shiftPaintP_C]

theorem shiftPaintQ_C_eq (τ : PBP) (i j : ℕ) :
    shiftPaintQ_C τ i j = τ.Q.paint i j := rfl

/-! ## Main construction: shapeShiftC -/

/-- Edit only the first column of P.

    Produces a new C-type PBP from `τ` with:
      - `Q` shape and paint completely unchanged;
      - `P` shape replaced by `μP'`;
      - `P` col-0 paint replaced by `pPaint0`;
      - `P` cols ≥ 1 paint copied from `τ.P`.

    This function assumes the legality proofs and holds Q fixed. -/
noncomputable def shapeShiftC (τ : PBP) (hγ : τ.γ = .C)
    (μP' : YoungDiagram) (pPaint0 : ℕ → DRCSymbol)
    (hP'S : ∀ i j, (i, j + 1) ∈ μP' ↔ (i, j + 1) ∈ τ.P.shape)
    (h_p0_outside : ∀ i, (i, 0) ∉ μP' → pPaint0 i = .dot)
    (h_p0_allowed : ∀ i, (i, 0) ∈ μP' → (pPaint0 i).allowed .C .L)
    (h_dot_match_zero : ∀ i,
      ((i, 0) ∈ μP' ∧ pPaint0 i = .dot) ↔
      ((i, 0) ∈ τ.Q.shape ∧ τ.Q.paint i 0 = .dot))
    (h_mono_col0_col0 : ∀ i₁ i₂, i₁ ≤ i₂ → (i₂, 0) ∈ μP' →
      (pPaint0 i₁).layerOrd ≤ (pPaint0 i₂).layerOrd)
    (h_mono_col0_succ : ∀ i₁ i₂ j, i₁ ≤ i₂ → (i₂, j + 1) ∈ τ.P.shape →
      (pPaint0 i₁).layerOrd ≤ (τ.P.paint i₂ (j + 1)).layerOrd)
    (h_row_s : ∀ i (s₁ s₂ : Side) (j₁ j₂ : ℕ),
      paintBySide ⟨μP', shiftPaintP_C τ pPaint0, by
        intro i' j' hmem
        match j' with
        | 0 => simp [shiftPaintP_C]; exact h_p0_outside i' hmem
        | j'' + 1 =>
            simp [shiftPaintP_C]
            exact τ.P.paint_outside i' (j'' + 1) ((hP'S i' j'').not.mp hmem)⟩
                  τ.Q s₁ i j₁ = .s →
      paintBySide ⟨μP', shiftPaintP_C τ pPaint0, by
        intro i' j' hmem
        match j' with
        | 0 => simp [shiftPaintP_C]; exact h_p0_outside i' hmem
        | j'' + 1 =>
            simp [shiftPaintP_C]
            exact τ.P.paint_outside i' (j'' + 1) ((hP'S i' j'').not.mp hmem)⟩
                  τ.Q s₂ i j₂ = .s →
      s₁ = s₂ ∧ j₁ = j₂)
    (h_row_r : ∀ i (s₁ s₂ : Side) (j₁ j₂ : ℕ),
      paintBySide ⟨μP', shiftPaintP_C τ pPaint0, by
        intro i' j' hmem
        match j' with
        | 0 => simp [shiftPaintP_C]; exact h_p0_outside i' hmem
        | j'' + 1 =>
            simp [shiftPaintP_C]
            exact τ.P.paint_outside i' (j'' + 1) ((hP'S i' j'').not.mp hmem)⟩
                  τ.Q s₁ i j₁ = .r →
      paintBySide ⟨μP', shiftPaintP_C τ pPaint0, by
        intro i' j' hmem
        match j' with
        | 0 => simp [shiftPaintP_C]; exact h_p0_outside i' hmem
        | j'' + 1 =>
            simp [shiftPaintP_C]
            exact τ.P.paint_outside i' (j'' + 1) ((hP'S i' j'').not.mp hmem)⟩
                  τ.Q s₂ i j₂ = .r →
      s₁ = s₂ ∧ j₁ = j₂)
    (h_col_c_0 : ∀ i₁ i₂, pPaint0 i₁ = .c → pPaint0 i₂ = .c → i₁ = i₂)
    (h_col_d_0 : ∀ i₁ i₂, pPaint0 i₁ = .d → pPaint0 i₂ = .d → i₁ = i₂) : PBP where
  γ := .C
  P := { shape := μP'
         paint := shiftPaintP_C τ pPaint0
         paint_outside := by
           intro i j hmem
           match j with
           | 0 => simp [shiftPaintP_C]; exact h_p0_outside i hmem
           | j' + 1 =>
               simp [shiftPaintP_C]
               exact τ.P.paint_outside i (j' + 1) ((hP'S i j').not.mp hmem) }
  Q := τ.Q
  sym_P := by
    intro i j hmem
    match j with
    | 0 => simp [shiftPaintP_C]; exact h_p0_allowed i hmem
    | j' + 1 =>
        simp [shiftPaintP_C]
        exact hγ ▸ τ.sym_P i (j' + 1) ((hP'S i j').mp hmem)
  sym_Q := by intro i j hmem; rw [← hγ]; exact τ.sym_Q i j hmem
  dot_match := by
    intro i j
    show (i, j) ∈ μP' ∧ shiftPaintP_C τ pPaint0 i j = .dot ↔
         (i, j) ∈ τ.Q.shape ∧ τ.Q.paint i j = .dot
    match j with
    | 0 =>
        rw [shiftPaintP_C_zero]
        exact h_dot_match_zero i
    | j' + 1 =>
        rw [shiftPaintP_C_succ]
        constructor
        · intro ⟨hmemP', hpaintP'⟩
          exact (τ.dot_match i (j' + 1)).mp ⟨(hP'S i j').mp hmemP', hpaintP'⟩
        · intro ⟨hmemQ, hpaintQ⟩
          have ⟨hmemP, hpaintP⟩ := (τ.dot_match i (j' + 1)).mpr ⟨hmemQ, hpaintQ⟩
          exact ⟨(hP'S i j').mpr hmemP, hpaintP⟩
  mono_P := by
    intro i₁ j₁ i₂ j₂ hi hj hmem₂
    show (shiftPaintP_C τ pPaint0 i₁ j₁).layerOrd ≤
         (shiftPaintP_C τ pPaint0 i₂ j₂).layerOrd
    match j₁, j₂, hj with
    | 0, 0, _ =>
        rw [shiftPaintP_C_zero, shiftPaintP_C_zero]
        exact h_mono_col0_col0 i₁ i₂ hi hmem₂
    | j₁' + 1, j₂' + 1, hj =>
        rw [shiftPaintP_C_succ, shiftPaintP_C_succ]
        exact τ.mono_P i₁ (j₁' + 1) i₂ (j₂' + 1) hi hj ((hP'S i₂ j₂').mp hmem₂)
    | 0, j₂' + 1, _ =>
        rw [shiftPaintP_C_zero, shiftPaintP_C_succ]
        exact h_mono_col0_succ i₁ i₂ j₂' hi ((hP'S i₂ j₂').mp hmem₂)
  mono_Q := τ.mono_Q
  row_s := h_row_s
  row_r := h_row_r
  col_c_P := by
    intro j i₁ i₂ h₁ h₂
    show i₁ = i₂
    -- h₁, h₂ have type {shape, paint, ..}.paint i₁ 0 = .c, need to reduce
    change shiftPaintP_C τ pPaint0 i₁ j = .c at h₁
    change shiftPaintP_C τ pPaint0 i₂ j = .c at h₂
    match j with
    | 0 =>
        rw [shiftPaintP_C_zero] at h₁ h₂; exact h_col_c_0 i₁ i₂ h₁ h₂
    | j' + 1 =>
        rw [shiftPaintP_C_succ] at h₁ h₂; exact τ.col_c_P (j' + 1) i₁ i₂ h₁ h₂
  col_c_Q := τ.col_c_Q
  col_d_P := by
    intro j i₁ i₂ h₁ h₂
    show i₁ = i₂
    change shiftPaintP_C τ pPaint0 i₁ j = .d at h₁
    change shiftPaintP_C τ pPaint0 i₂ j = .d at h₂
    match j with
    | 0 =>
        rw [shiftPaintP_C_zero] at h₁ h₂; exact h_col_d_0 i₁ i₂ h₁ h₂
    | j' + 1 =>
        rw [shiftPaintP_C_succ] at h₁ h₂; exact τ.col_d_P (j' + 1) i₁ i₂ h₁ h₂
  col_d_Q := τ.col_d_Q

/-- Shape-shift γ = C. -/
theorem shapeShiftC_γ (τ : PBP) (hγ : τ.γ = .C)
    (μP' : YoungDiagram) (pPaint0 : ℕ → DRCSymbol) hP'S h_p0_out h_p0_al
    h_dm h_mc0 h_mcs h_rs h_rr h_cc h_cd :
    (shapeShiftC τ hγ μP' pPaint0 hP'S h_p0_out h_p0_al h_dm h_mc0 h_mcs h_rs h_rr h_cc h_cd).γ = .C := rfl

/-- Shape-shift P.shape = μP'. -/
theorem shapeShiftC_P_shape (τ : PBP) (hγ : τ.γ = .C)
    (μP' : YoungDiagram) (pPaint0 : ℕ → DRCSymbol) hP'S h_p0_out h_p0_al
    h_dm h_mc0 h_mcs h_rs h_rr h_cc h_cd :
    (shapeShiftC τ hγ μP' pPaint0 hP'S h_p0_out h_p0_al h_dm h_mc0 h_mcs h_rs h_rr h_cc h_cd).P.shape = μP' := rfl

/-- Shape-shift Q = τ.Q. -/
theorem shapeShiftC_Q (τ : PBP) (hγ : τ.γ = .C)
    (μP' : YoungDiagram) (pPaint0 : ℕ → DRCSymbol) hP'S h_p0_out h_p0_al
    h_dm h_mc0 h_mcs h_rs h_rr h_cc h_cd :
    (shapeShiftC τ hγ μP' pPaint0 hP'S h_p0_out h_p0_al h_dm h_mc0 h_mcs h_rs h_rr h_cc h_cd).Q = τ.Q := rfl

/-! ## Identity special case

The trivial identity shape-shift (μP' = τ.P.shape, pPaint0 = τ.P.paint · 0)
returns τ up to γ-rewrite. -/

/-- Key simp-reduction: `shiftPaintP_C τ (fun i => τ.P.paint i 0) = τ.P.paint`. -/
theorem shiftPaintP_C_id_eq (τ : PBP) (i j : ℕ) :
    shiftPaintP_C τ (fun i => τ.P.paint i 0) i j = τ.P.paint i j := by
  match j with
  | 0 => rw [shiftPaintP_C_zero]
  | j' + 1 => rw [shiftPaintP_C_succ]

/-- Identity shape-shift for C: apply shapeShiftC with μP' = τ.P.shape and
    pPaint0 = τ.P.paint · 0. Returns a PBP equal to τ (with γ normalized). -/
noncomputable def shapeShiftC_id (τ : PBP) (hγ : τ.γ = .C) : PBP :=
  shapeShiftC τ hγ τ.P.shape (fun i => τ.P.paint i 0)
    (fun _ _ => Iff.rfl)
    (fun i => τ.P.paint_outside i 0)
    (fun i hmem => hγ ▸ τ.sym_P i 0 hmem)
    (fun i => (τ.dot_match i 0))
    (fun i₁ i₂ hi hmem₂ => τ.mono_P i₁ 0 i₂ 0 hi le_rfl hmem₂)
    (fun i₁ i₂ j hi hmem₂ => τ.mono_P i₁ 0 i₂ (j + 1) hi (by omega) hmem₂)
    (by
      intro i s₁ s₂ j₁ j₂ h₁ h₂
      have k1 : paintBySide τ.P τ.Q s₁ i j₁ = .s := by
        cases s₁ with
        | L => show τ.P.paint i j₁ = .s; rw [← shiftPaintP_C_id_eq τ i j₁]; exact h₁
        | R => exact h₁
      have k2 : paintBySide τ.P τ.Q s₂ i j₂ = .s := by
        cases s₂ with
        | L => show τ.P.paint i j₂ = .s; rw [← shiftPaintP_C_id_eq τ i j₂]; exact h₂
        | R => exact h₂
      exact τ.row_s i s₁ s₂ j₁ j₂ k1 k2)
    (by
      intro i s₁ s₂ j₁ j₂ h₁ h₂
      have k1 : paintBySide τ.P τ.Q s₁ i j₁ = .r := by
        cases s₁ with
        | L => show τ.P.paint i j₁ = .r; rw [← shiftPaintP_C_id_eq τ i j₁]; exact h₁
        | R => exact h₁
      have k2 : paintBySide τ.P τ.Q s₂ i j₂ = .r := by
        cases s₂ with
        | L => show τ.P.paint i j₂ = .r; rw [← shiftPaintP_C_id_eq τ i j₂]; exact h₂
        | R => exact h₂
      exact τ.row_r i s₁ s₂ j₁ j₂ k1 k2)
    (fun i₁ i₂ h₁ h₂ => τ.col_c_P 0 i₁ i₂ h₁ h₂)
    (fun i₁ i₂ h₁ h₂ => τ.col_d_P 0 i₁ i₂ h₁ h₂)

/-- The identity shape-shift equals τ (as a PBP). -/
theorem shapeShiftC_id_eq (τ : PBP) (hγ : τ.γ = .C) :
    shapeShiftC_id τ hγ = τ := by
  apply PBP.ext''
  · simp [shapeShiftC_id, shapeShiftC]; exact hγ.symm
  · apply PaintedYoungDiagram.ext'
    · rfl
    · ext i j
      simp only [shapeShiftC_id, shapeShiftC]
      match j with
      | 0 => rw [shiftPaintP_C_zero]
      | j' + 1 => rw [shiftPaintP_C_succ]
  · rfl


/-- Applying the identity shape-shift twice returns τ. -/
theorem shapeShiftC_id_involution (τ : PBP) (hγ : τ.γ = .C) :
    shapeShiftC_id (shapeShiftC_id τ hγ) (by rw [shapeShiftC_id_eq]; exact hγ) = τ := by
  rw [shapeShiftC_id_eq, shapeShiftC_id_eq]


/-- Identity shape-shift as a map on PBPSet. -/
noncomputable def shapeShiftC_PBPSet {μP μQ : YoungDiagram}
    (τ : PBPSet .C μP μQ) : PBPSet .C μP μQ :=
  ⟨shapeShiftC_id τ.val τ.prop.1, by
    rw [shapeShiftC_id_eq]; exact τ.prop⟩

/-- A fixed-shape identity check for the restricted helper. -/
theorem card_PBPSet_C_id (μP μQ : YoungDiagram) :
    Fintype.card (PBPSet .C μP μQ) = Fintype.card (PBPSet .C μP μQ) := by
  apply Fintype.card_congr
  refine {
    toFun := shapeShiftC_PBPSet
    invFun := shapeShiftC_PBPSet
    left_inv := fun τ => ?_
    right_inv := fun τ => ?_
  }
  · apply Subtype.ext
    simp only [shapeShiftC_PBPSet]
    rw [shapeShiftC_id_eq, shapeShiftC_id_eq]
  · apply Subtype.ext
    simp only [shapeShiftC_PBPSet]
    rw [shapeShiftC_id_eq, shapeShiftC_id_eq]

/-! ## First-column values with zero-based row arguments

Both c1_orig and c1_new below are *bottom row indices*, i.e. heights minus one.
For source heights (k+1,m) the arguments are (k,m). The adjacent cell touched
in (b.1) and the right shape are handled in ShapeShiftCFull. -/

/-- First-column part only of the four forward formulas in §10.2. -/
noncomputable def shiftPaintP_C_concrete (τ : PBP) (c1_orig c1_new : ℕ) :
    ℕ → DRCSymbol := fun i =>
  let p0 := τ.P.paint c1_orig 0
  let p0_prev := τ.P.paint (c1_orig - 1) 0
  let p0_col1 := τ.P.paint c1_orig 1
  let c2_orig := τ.P.shape.colLen 1
  if p0 ≠ .dot then
    if 1 ≤ c1_orig ∧ p0_prev = .c then
      -- Case (a.1)
      if c1_orig - 1 ≤ i ∧ i + 1 < c1_new then .r
      else if i + 1 = c1_new then .c
      else if i = c1_new then .d
      else τ.P.paint i 0
    else
      -- Case (a.2)
      if c1_orig ≤ i ∧ i < c1_new then .r
      else if i = c1_new then p0
      else τ.P.paint i 0
  else
    if c2_orig = c1_orig + 1 ∧ p0_col1 = .r then
      if c1_orig ≤ i ∧ i < c1_new then .r
      else if i = c1_new then .d
      else τ.P.paint i 0
    else
      -- Case (b.2)
      if c1_orig ≤ i ∧ i + 1 < c1_new then .r
      else if i + 1 = c1_new then .c
      else if i = c1_new then .d
      else τ.P.paint i 0

/-! ### Case-split unfold lemmas -/

/-- Case (a.1) unfold. -/
theorem shiftPaintP_C_concrete_case_a1 (τ : PBP) (c1_orig c1_new i : ℕ)
    (h_p0 : τ.P.paint c1_orig 0 ≠ .dot)
    (h_prev : 1 ≤ c1_orig ∧ τ.P.paint (c1_orig - 1) 0 = .c) :
    shiftPaintP_C_concrete τ c1_orig c1_new i =
      (if c1_orig - 1 ≤ i ∧ i + 1 < c1_new then .r
       else if i + 1 = c1_new then .c
       else if i = c1_new then .d
       else τ.P.paint i 0) := by
  simp only [shiftPaintP_C_concrete]
  rw [if_pos h_p0, if_pos h_prev]

/-- Case (a.2) unfold. -/
theorem shiftPaintP_C_concrete_case_a2 (τ : PBP) (c1_orig c1_new i : ℕ)
    (h_p0 : τ.P.paint c1_orig 0 ≠ .dot)
    (h_prev : ¬ (1 ≤ c1_orig ∧ τ.P.paint (c1_orig - 1) 0 = .c)) :
    shiftPaintP_C_concrete τ c1_orig c1_new i =
      (if c1_orig ≤ i ∧ i < c1_new then .r
       else if i = c1_new then τ.P.paint c1_orig 0
       else τ.P.paint i 0) := by
  simp only [shiftPaintP_C_concrete]
  rw [if_pos h_p0, if_neg h_prev]

/-- Case (b.2), including the one-box extension where the r interval is empty. -/
theorem shiftPaintP_C_concrete_case_b2 (τ : PBP) (c1_orig c1_new i : ℕ)
    (h_p0 : τ.P.paint c1_orig 0 = .dot)
    (h_b1_neg : ¬ (τ.P.shape.colLen 1 = c1_orig + 1 ∧ τ.P.paint c1_orig 1 = .r)) :
    shiftPaintP_C_concrete τ c1_orig c1_new i =
      (if c1_orig ≤ i ∧ i + 1 < c1_new then .r
       else if i + 1 = c1_new then .c
       else if i = c1_new then .d
       else τ.P.paint i 0) := by
  simp only [shiftPaintP_C_concrete]
  rw [if_neg (by simp [h_p0]), if_neg h_b1_neg]

/-- First-column part of (b.1). -/
theorem shiftPaintP_C_concrete_case_b1 (τ : PBP) (c1_orig c1_new i : ℕ)
    (h_p0 : τ.P.paint c1_orig 0 = .dot)
    (h_b1 : τ.P.shape.colLen 1 = c1_orig + 1 ∧ τ.P.paint c1_orig 1 = .r) :
    shiftPaintP_C_concrete τ c1_orig c1_new i =
      (if c1_orig ≤ i ∧ i < c1_new then .r
       else if i = c1_new then .d else τ.P.paint i 0) := by
  simp only [shiftPaintP_C_concrete]
  rw [if_neg (by simp [h_p0]), if_pos h_b1]

/-! ### Local checks on the first-column helper -/

/-- The concrete Case (a.2) paint is always in the C-left allowed set. -/
theorem shiftPaintP_C_concrete_case_a2_allowed (τ : PBP) (hγ : τ.γ = .C)
    (c1_orig c1_new i : ℕ)
    (h_p0 : τ.P.paint c1_orig 0 ≠ .dot)
    (h_prev : ¬ (1 ≤ c1_orig ∧ τ.P.paint (c1_orig - 1) 0 = .c)) :
    (shiftPaintP_C_concrete τ c1_orig c1_new i).allowed .C .L := by
  rw [shiftPaintP_C_concrete_case_a2 τ c1_orig c1_new i h_p0 h_prev]
  split_ifs with h1 h2
  · -- value = .r
    simp [DRCSymbol.allowed]
  · -- value = τ.P.paint c1_orig 0 (non-dot)
    -- Need (i, 0) ∈ τ.P.shape for this to be allowed; follows from p0 ≠ .dot ∧ paint_outside.
    have hmem : (c1_orig, 0) ∈ τ.P.shape := by
      by_contra hnot
      exact h_p0 (τ.P.paint_outside c1_orig 0 hnot)
    exact hγ ▸ τ.sym_P c1_orig 0 hmem
  · -- value = τ.P.paint i 0
    by_cases hmem' : (i, 0) ∈ τ.P.shape
    · exact hγ ▸ τ.sym_P i 0 hmem'
    · rw [τ.P.paint_outside i 0 hmem']
      simp [DRCSymbol.allowed]

/-- The concrete Case (a.1) paint is always in the C-left allowed set. -/
theorem shiftPaintP_C_concrete_case_a1_allowed (τ : PBP) (hγ : τ.γ = .C)
    (c1_orig c1_new i : ℕ)
    (h_p0 : τ.P.paint c1_orig 0 ≠ .dot)
    (h_prev : 1 ≤ c1_orig ∧ τ.P.paint (c1_orig - 1) 0 = .c) :
    (shiftPaintP_C_concrete τ c1_orig c1_new i).allowed .C .L := by
  rw [shiftPaintP_C_concrete_case_a1 τ c1_orig c1_new i h_p0 h_prev]
  split_ifs
  · simp [DRCSymbol.allowed]
  · simp [DRCSymbol.allowed]
  · simp [DRCSymbol.allowed]
  · by_cases hmem' : (i, 0) ∈ τ.P.shape
    · exact hγ ▸ τ.sym_P i 0 hmem'
    · rw [τ.P.paint_outside i 0 hmem']
      simp [DRCSymbol.allowed]

/-- The concrete Case (b.2) paint is always in the C-left allowed set. -/
theorem shiftPaintP_C_concrete_case_b2_allowed (τ : PBP) (hγ : τ.γ = .C)
    (c1_orig c1_new i : ℕ)
    (h_p0 : τ.P.paint c1_orig 0 = .dot)
    (h_b1_neg : ¬ (τ.P.shape.colLen 1 = c1_orig + 1 ∧ τ.P.paint c1_orig 1 = .r)) :
    (shiftPaintP_C_concrete τ c1_orig c1_new i).allowed .C .L := by
  rw [shiftPaintP_C_concrete_case_b2 τ c1_orig c1_new i h_p0 h_b1_neg]
  split_ifs
  · simp [DRCSymbol.allowed]
  · simp [DRCSymbol.allowed]
  · simp [DRCSymbol.allowed]
  · by_cases hmem' : (i, 0) ∈ τ.P.shape
    · exact hγ ▸ τ.sym_P i 0 hmem'
    · rw [τ.P.paint_outside i 0 hmem']
      simp [DRCSymbol.allowed]

/-! ### Column-uniqueness obligations

`h_col_c_0` and `h_col_d_0` for each concrete case. Both c and d are
each placed at exactly one row (`c1_new - 1` or `c1_new`), with τ.P.paint
fallback for rows outside the insertion range. -/

/-- Column uniqueness of `c` for Case (a.2), specialized to `c1_orig < c1_new`
    and the assumption that `τ.P.paint c1_orig 0 = .c` (which, combined with
    `h_p0 : p0 ≠ .dot` and the Case (a.2) choice, is the only way Case (a.2)
    produces `.c` at row c1_new).

    If `τ.P.paint c1_orig 0 ≠ .c` the concrete paint produces no `.c` at all on
    the "copy" row; the claim still holds but the proof is different. Here we
    take the positive-copy hypothesis to keep the proof compact. -/
theorem shiftPaintP_C_concrete_case_a2_col_c (τ : PBP)
    (c1_orig c1_new i₁ i₂ : ℕ) (hlt : c1_orig < c1_new)
    (h_p0_c : τ.P.paint c1_orig 0 = .c)
    (h_prev : ¬ (1 ≤ c1_orig ∧ τ.P.paint (c1_orig - 1) 0 = .c))
    (hc1 : shiftPaintP_C_concrete τ c1_orig c1_new i₁ = .c)
    (hc2 : shiftPaintP_C_concrete τ c1_orig c1_new i₂ = .c) : i₁ = i₂ := by
  have h_p0 : τ.P.paint c1_orig 0 ≠ .dot := by rw [h_p0_c]; decide
  -- Show each of i₁, i₂ must equal c1_new.
  suffices h : ∀ i, shiftPaintP_C_concrete τ c1_orig c1_new i = .c → i = c1_new by
    rw [h i₁ hc1, h i₂ hc2]
  intro i hc
  rw [shiftPaintP_C_concrete_case_a2 τ c1_orig c1_new i h_p0 h_prev] at hc
  by_cases h1 : c1_orig ≤ i ∧ i < c1_new
  · rw [if_pos h1] at hc; exact absurd hc (by decide)
  · rw [if_neg h1] at hc
    by_cases h2 : i = c1_new
    · exact h2
    · rw [if_neg h2] at hc
      -- τ.P.paint i 0 = .c, combined with τ.P.paint c1_orig 0 = .c gives
      -- i = c1_orig via τ.col_c_P; but then c1_orig ≤ i ∧ i < c1_new holds,
      -- contradicting h1.
      have hi_eq : i = c1_orig := τ.col_c_P 0 i c1_orig hc h_p0_c
      push_neg at h1
      have := h1 (hi_eq.symm ▸ le_refl c1_orig)
      omega

/-- Column uniqueness of `d` for Case (a.2), specialized to `τ.P.paint c1_orig 0 = .d`. -/
theorem shiftPaintP_C_concrete_case_a2_col_d (τ : PBP)
    (c1_orig c1_new i₁ i₂ : ℕ) (hlt : c1_orig < c1_new)
    (h_p0_d : τ.P.paint c1_orig 0 = .d)
    (h_prev : ¬ (1 ≤ c1_orig ∧ τ.P.paint (c1_orig - 1) 0 = .c))
    (hc1 : shiftPaintP_C_concrete τ c1_orig c1_new i₁ = .d)
    (hc2 : shiftPaintP_C_concrete τ c1_orig c1_new i₂ = .d) : i₁ = i₂ := by
  have h_p0 : τ.P.paint c1_orig 0 ≠ .dot := by rw [h_p0_d]; decide
  suffices h : ∀ i, shiftPaintP_C_concrete τ c1_orig c1_new i = .d → i = c1_new by
    rw [h i₁ hc1, h i₂ hc2]
  intro i hc
  rw [shiftPaintP_C_concrete_case_a2 τ c1_orig c1_new i h_p0 h_prev] at hc
  by_cases h1 : c1_orig ≤ i ∧ i < c1_new
  · rw [if_pos h1] at hc; exact absurd hc (by decide)
  · rw [if_neg h1] at hc
    by_cases h2 : i = c1_new
    · exact h2
    · rw [if_neg h2] at hc
      have hi_eq : i = c1_orig := τ.col_d_P 0 i c1_orig hc h_p0_d
      push_neg at h1
      have := h1 (hi_eq.symm ▸ le_refl c1_orig)
      omega

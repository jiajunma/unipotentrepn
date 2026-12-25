import CombUnipotent.MYD.Primitive
import CombUnipotent.MYD.Prop11_5_AtomicDischarge
import CombUnipotent.CountingProof.Section10

/-!
# Weyl shapes and changes of the primitive-pair selection

The parameters in [BMSZb, §10.2] have a common dual partition. We derive the
shape hypotheses of Lemma 10.3 from (8.9), without requiring the later pairs
to be unselected. In C and M we also check the real-form constraint (8.15).
-/

namespace DualPart

/-- The set (8.14) for the indicated label and selection. -/
abbrev Paintings (dp : DualPart) (γ : RootType) (wp : PPSet) :=
  PBPSet γ (shapes dp γ wp).1 (shapes dp γ wp).2

/-- Selections remain admissible when an index is deleted. -/
theorem erase_mem_selections {dp : DualPart} {γ : RootType} {wp : PPSet}
    (h : wp ∈ selections dp γ) (k : ℕ) : wp.erase k ∈ selections dp γ := by
  rw [selections, Finset.mem_powerset] at h ⊢
  exact (Finset.erase_subset _ _).trans h

/-- A pair of heights in (8.9) depends only on the choice at its own index. -/
theorem shapes_pair_congr (dp : DualPart) (γ : RootType) {u v : PPSet} {k : ℕ}
    (h : k ∈ u ↔ k ∈ v) :
    (shapes dp γ u).1.colLen (leftSlot γ k) = (shapes dp γ v).1.colLen (leftSlot γ k) ∧
    (shapes dp γ u).2.colLen (rightSlot γ k) = (shapes dp γ v).2.colLen (rightSlot γ k) := by
  apply Prod.mk.inj
  rw [shapes_pair, shapes_pair]
  simp only [h]

private theorem first_C (dp : DualPart) (wp : PPSet) (h : 0 ∈ wp) :
    ((shapes dp .C wp).1.colLen 0 = (row dp 1 + 1) / 2 ∧
     (shapes dp .C wp).2.colLen 0 = (row dp 2 - 1) / 2) ∧
    ((shapes dp .C (wp.erase 0)).1.colLen 0 = (row dp 2 + 1) / 2 ∧
     (shapes dp .C (wp.erase 0)).2.colLen 0 = (row dp 1 - 1) / 2) := by
  constructor
  · simpa [leftSlot, rightSlot, oddRows, pairHeights, RootType.pairStart, h] using
      shapes_pair dp .C wp 0
  · simpa [leftSlot, rightSlot, oddRows, pairHeights, RootType.pairStart] using
      shapes_pair dp .C (wp.erase 0) 0

/-- Orient the type C shift from the erased selection to the full one.
A primitive odd-row pair has a positive second row, even at the boundary. -/
theorem shapeShiftC_rel {dp : DualPart} {wp : PPSet} (hg : GoodParity dp .C)
    (hw : wp ∈ selections dp .C) (h : 0 ∈ wp) :
    ShapeShiftC.Rel (shapes dp .C (wp.erase 0)).1 (shapes dp .C (wp.erase 0)).2
      (shapes dp .C wp).1 (shapes dp .C wp).2 := by
  have hi : 0 ∈ primitivePairs dp .C := Finset.mem_powerset.mp hw h
  have hd := (mem_primitivePairs dp .C 0).mp hi
  have hp := (mem_primitivePairs_of_goodParity hg 0).mp hi
  simp [RootType.pairStart, oddRows] at hd hp
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := first_C dp wp h
  have htail (j : ℕ) := shapes_pair_congr dp .C (u := wp) (v := wp.erase 0)
    (k := j + 1) (by simp)
  exact ⟨by omega, by omega, by omega, by omega, fun j ↦ (htail j).1, fun j ↦ (htail j).2⟩

/-- The actual equivalence of Lemma 10.3 on the shapes of a fixed dual partition. -/
noncomputable def pairShiftC {dp : DualPart} {wp : PPSet} (hg : GoodParity dp .C)
    (hw : wp ∈ selections dp .C) (h : 0 ∈ wp) :
    Paintings dp .C (wp.erase 0) ≃ Paintings dp .C wp :=
  shapeShiftCEquiv (shapeShiftC_rel hg hw h)

theorem card_erase_zero_C {dp : DualPart} {wp : PPSet} (hg : GoodParity dp .C)
    (hw : wp ∈ selections dp .C) :
    Fintype.card (Paintings dp .C wp) = Fintype.card (Paintings dp .C (wp.erase 0)) := by
  by_cases h : 0 ∈ wp
  · exact (prop_10_2_PBP_C (shapeShiftC_rel hg hw h)).symm
  · rw [Finset.erase_eq_of_notMem h]

/-- The M-type first columns swap, including the case of an unpaired last row.
No parity or later-index hypotheses are needed for this identity. -/
theorem shapeShiftM_swap (dp : DualPart) (wp : PPSet) (h : 0 ∈ wp) :
    (shapes dp .M (wp.erase 0)).1.colLen 0 = (shapes dp .M wp).2.colLen 0 ∧
    (shapes dp .M (wp.erase 0)).2.colLen 0 = (shapes dp .M wp).1.colLen 0 := by
  have h₁ := shapes_pair dp .M wp 0
  have h₂ := shapes_pair dp .M (wp.erase 0) 0
  simp [leftSlot, rightSlot, oddRows, pairHeights, h] at h₁ h₂
  exact ⟨h₂.1.trans h₁.2.symm, h₂.2.trans h₁.1.symm⟩

theorem card_erase_zero_M (dp : DualPart) (wp : PPSet) :
    Fintype.card (Paintings dp .M wp) = Fintype.card (Paintings dp .M (wp.erase 0)) := by
  by_cases h : 0 ∈ wp
  · have h₀ := shapeShiftM_swap dp wp h
    have hs (j : ℕ) := shapes_pair_congr dp .M (u := wp.erase 0) (v := wp)
      (k := j + 1) (by simp)
    apply prop_10_2_PBP_M
    · intro i
      rw [YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_colLen, h₀.1]
    · intro i j
      rw [YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_colLen]
      exact iff_of_eq (congrArg (i < ·) (hs j).1)
    · intro i
      rw [YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_colLen, h₀.2]
    · intro i j
      rw [YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_colLen]
      exact iff_of_eq (congrArg (i < ·) (hs j).2)
  · rw [Finset.erase_eq_of_notMem h]

/-- The first-pair instance of Proposition 10.2 for the full type. -/
theorem card_erase_zero {dp : DualPart} {γ : RootType} {wp : PPSet}
    (hc : γ = .C ∨ γ = .M) (hg : GoodParity dp γ) (hw : wp ∈ selections dp γ) :
    Fintype.card (Paintings dp γ wp) = Fintype.card (Paintings dp γ (wp.erase 0)) := by
  rcases hc with rfl | rfl
  · exact card_erase_zero_C hg hw
  · exact card_erase_zero_M _ _

/-! ## Counting at fixed signature -/

/-- In C and M the sum of the heights of a pair of columns does not depend on
the selection. In C a tailed final pair cannot be selected. -/
theorem column_sum_CM {dp : DualPart} {γ : RootType} {wp : PPSet}
    (hc : γ = .C ∨ γ = .M) (hg : GoodParity dp γ) (hw : wp ∈ selections dp γ) (j : ℕ) :
    (shapes dp γ wp).1.colLen j + (shapes dp γ wp).2.colLen j =
    (shapes dp γ ∅).1.colLen j + (shapes dp γ ∅).2.colLen j := by
  have hs := shapes_pair dp γ wp j
  have he := shapes_pair dp γ ∅ j
  rcases hc with rfl | rfl
  · by_cases h : j ∈ wp
    · have hp := (mem_primitivePairs_of_goodParity hg j).mp (Finset.mem_powerset.mp hw h)
      simp [oddRows] at hp
      simp [leftSlot, rightSlot, pairHeights, oddRows, h] at hs he
      omega
    · have hh := shapes_pair_congr dp .C (u := wp) (v := ∅) (k := j) (by simp [h])
      exact congrArg₂ (· + ·) hh.1 hh.2
  · by_cases h : j ∈ wp <;>
      simp [leftSlot, rightSlot, pairHeights, oddRows, h] at hs he <;> omega

private theorem cells_sum (μ : YoungDiagram) {s : Finset ℕ}
    (h : μ.cells.image Prod.snd ⊆ s) :
    μ.cells.card = ∑ j ∈ s, μ.colLen j := by
  simp only [YoungDiagram.colLen_eq_card, YoungDiagram.col]
  exact Finset.card_eq_sum_card_fiberwise (fun _ hm ↦ h (Finset.mem_image_of_mem _ hm))

/-- Count all boxes of the special shapes, the common rank in C and M. -/
def specialSize (dp : DualPart) (γ : RootType) : ℕ :=
  (shapes dp γ ∅).1.cells.card + (shapes dp γ ∅).2.cells.card

theorem size_CM {dp : DualPart} {γ : RootType} {wp : PPSet} (hc : γ = .C ∨ γ = .M)
    (hg : GoodParity dp γ) (hw : wp ∈ selections dp γ) :
    (shapes dp γ wp).1.cells.card + (shapes dp γ wp).2.cells.card = specialSize dp γ := by
  let cols := fun (w : PPSet) ↦
    (shapes dp γ w).1.cells.image Prod.snd ∪ (shapes dp γ w).2.cells.image Prod.snd
  let s := cols wp ∪ cols ∅
  have add (w : PPSet) (h : cols w ⊆ s) :
      (shapes dp γ w).1.cells.card + (shapes dp γ w).2.cells.card =
        ∑ j ∈ s, ((shapes dp γ w).1.colLen j + (shapes dp γ w).2.colLen j) := by
    rw [Finset.sum_add_distrib]
    exact congrArg₂ (· + ·)
      (cells_sum _ (Finset.subset_union_left.trans h))
      (cells_sum _ (Finset.subset_union_right.trans h))
  rw [specialSize, add wp Finset.subset_union_left, add ∅ Finset.subset_union_right]
  exact Finset.sum_congr rfl (fun j _ ↦ column_sum_CM hc hg hw j)

theorem signature_CM {dp : DualPart} {γ : RootType} {wp : PPSet}
    (hc : γ = .C ∨ γ = .M) (hg : GoodParity dp γ) (hw : wp ∈ selections dp γ)
    (t : Paintings dp γ wp) :
    t.val.signature = (specialSize dp γ, specialSize dp γ) := by
  obtain ⟨t, ht, h₁, h₂⟩ := t
  have hs := size_CM hc hg hw
  rw [← h₁, ← h₂, t.P.card_eq_sum_countSym, t.Q.card_eq_sum_countSym] at hs
  rcases hc with rfl | rfl <;> simp [PBP.signature, ht] <;> omega

/-- The cardinality at one prescribed real-form signature, as in (8.15).
For B the two labels are counted separately. -/
noncomputable def cardAtSignature (dp : DualPart) (γ : RootType) (wp : PPSet)
    (pq : ℕ × ℕ) : ℕ :=
  (Finset.univ.filter fun t : Paintings dp γ wp ↦ t.val.signature = pq).card

theorem cardAtSignature_CM {dp : DualPart} {γ : RootType} {wp : PPSet}
    (hc : γ = .C ∨ γ = .M) (hg : GoodParity dp γ) (hw : wp ∈ selections dp γ)
    (pq : ℕ × ℕ) :
    cardAtSignature dp γ wp pq =
      if (specialSize dp γ, specialSize dp γ) = pq then Fintype.card (Paintings dp γ wp)
      else 0 := by
  by_cases h : (specialSize dp γ, specialSize dp γ) = pq <;>
    simp [cardAtSignature, signature_CM hc hg hw, h]

/-- Proposition 10.2 at fixed G for selections differing only in the first pair. -/
theorem cardAtSignature_erase_zero {dp : DualPart} {γ : RootType} {wp : PPSet}
    (hc : γ = .C ∨ γ = .M) (hg : GoodParity dp γ) (hw : wp ∈ selections dp γ)
    (pq : ℕ × ℕ) :
    cardAtSignature dp γ wp pq = cardAtSignature dp γ (wp.erase 0) pq := by
  rw [cardAtSignature_CM hc hg hw, cardAtSignature_CM hc hg (erase_mem_selections hw 0),
    card_erase_zero hc hg hw]

/-- If only the first pair can be primitive, this covers all selections. -/
theorem prop_10_2_first {dp : DualPart} {γ : RootType} (hc : γ = .C ∨ γ = .M)
    (hg : GoodParity dp γ) (h : primitivePairs dp γ ⊆ {0})
    {wp : PPSet} (hw : wp ∈ selections dp γ) (pq : ℕ × ℕ) :
    cardAtSignature dp γ wp pq = cardAtSignature dp γ ∅ pq := by
  have he : wp.erase 0 = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨hn, hm⟩ := Finset.mem_erase.mp hi
    exact hn (Finset.mem_singleton.mp (h (Finset.mem_powerset.mp hw hm)))
  rw [cardAtSignature_erase_zero hc hg hw, he]

/-! ## Simultaneous column swaps in type M

On one side of an M painting the three possible layers are a dot, a symbol
unique in a row, and a symbol unique in a column. The boxes to the left of
either of the first two layers must be dots. Since these dots are common to
both diagrams, one can splice entire columns from either side independently.
-/

namespace SwapM

private def middle : Side → DRCSymbol
  | .L => .s
  | .R => .r

private def last : Side → DRCSymbol
  | .L => .c
  | .R => .d

private structure Valid (s : Side) (D : PaintedYoungDiagram) : Prop where
  sym : ∀ i j, (D.paint i j).allowed .M s
  vert : ∀ i k j, i ≤ k → (k, j) ∈ D.shape →
    (D.paint i j).layerOrd ≤ (D.paint k j).layerOrd
  before : ∀ i j k, j < k → (i, k) ∈ D.shape → D.paint i k ≠ last s → D.paint i j = .dot
  once : ∀ j i k, D.paint i j = last s → D.paint k j = last s → i = k

private theorem before_aux (s : Side) (x y : DRCSymbol) :
    x.allowed .M s → y.allowed .M s → x.layerOrd ≤ y.layerOrd → y ≠ last s →
    (x = middle s → y = middle s → False) → x = .dot := by
  cases s <;> cases x <;> cases y <;> decide

private theorem valid_of {D : PaintedYoungDiagram} {s : Side}
    (hs : ∀ i j, (i, j) ∈ D.shape → (D.paint i j).allowed .M s)
    (hm : D.layerMonotone)
    (hr : ∀ i j k, D.paint i j = middle s → D.paint i k = middle s → j = k)
    (hc : ∀ j i k, D.paint i j = last s → D.paint k j = last s → i = k) :
    Valid s D := by
  have ha (i j : ℕ) : (D.paint i j).allowed .M s := by
    by_cases h : (i, j) ∈ D.shape
    · exact hs i j h
    · rw [D.paint_outside i j h]
      cases s <;> decide
  refine ⟨ha, fun i k j h h' ↦ hm i j k j h le_rfl h', ?_, hc⟩
  intro i j k hj hk hn
  have hle := hm i j i k le_rfl hj.le hk
  exact before_aux s _ _ (ha i j) (ha i k) hle hn (fun h₁ h₂ ↦ hj.ne (hr i j k h₁ h₂))

private theorem Valid.mono {s D} (h : Valid s D) : D.layerMonotone := by
  intro i j k l hik hjl hk
  have hv := h.vert i k j hik (D.shape.up_left_mem le_rfl hjl hk)
  refine hv.trans ?_
  rcases hjl.eq_or_lt with rfl | hj
  · exact le_rfl
  by_cases he : D.paint k l = last s
  · rw [he]
    have ha := h.sym k j
    cases s <;> cases hh : D.paint k j <;>
      simp [hh, last, DRCSymbol.allowed, DRCSymbol.layerOrd] at ha ⊢
  · rw [h.before k j l hj hk he]
    exact Nat.zero_le _

private theorem Valid.row {s D} (h : Valid s D) (i j k : ℕ)
    (hj : D.paint i j = middle s) (hk : D.paint i k = middle s) : j = k := by
  have ne (j k : ℕ) (h₁ : D.paint i j = middle s) (h₂ : D.paint i k = middle s) :
      ¬ j < k := by
    intro hlt
    have hm : (i, k) ∈ D.shape := by
      by_contra hn
      rw [D.paint_outside i k hn] at h₂
      cases s <;> contradiction
    have hd := h.before i j k hlt hm (by rw [h₂]; cases s <;> decide)
    rw [hd] at h₁
    cases s <;> contradiction
  exact le_antisymm (not_lt.mp (ne k j hk hj)) (not_lt.mp (ne j k hj hk))

private def flip : Side → Side
  | .L => .R
  | .R => .L

private def tr (D : PaintedYoungDiagram) : PaintedYoungDiagram where
  shape := D.shape
  paint i j := (D.paint i j).translateM
  paint_outside i j h := by rw [D.paint_outside i j h]; rfl

private theorem Valid.tr_valid {s D} (h : Valid s D) : Valid (flip s) (tr D) := by
  have eq (i j : ℕ) : (tr D).paint i j = last (flip s) ↔ D.paint i j = last s := by
    cases s
    · exact DRCSymbol.translateM_eq_d_iff
    · exact DRCSymbol.translateM_eq_c_iff
  constructor
  · intro i j
    cases s
    · exact DRCSymbol.translateM_allowed_L_to_R (h.sym i j)
    · exact DRCSymbol.translateM_allowed_R_to_L (h.sym i j)
  · intro i k j hik hk
    cases s
    · exact DRCSymbol.translateM_mono_L (h.sym i j) (h.sym k j) (h.vert i k j hik hk)
    · exact DRCSymbol.translateM_mono_R (h.sym i j) (h.sym k j) (h.vert i k j hik hk)
  · intro i j k hj hk hn
    exact DRCSymbol.translateM_eq_dot_iff.mpr (h.before i j k hj hk (mt (eq i k).mpr hn))
  · intro j i k hi hk
    exact h.once j i k ((eq i j).mp hi) ((eq k j).mp hk)

/-- The list of chosen columns can be arbitrary, provided the resulting shapes
are Young diagrams. One mixes unaltered columns of D with translated ones of E. -/
private def mix (D E : PaintedYoungDiagram) (w : PPSet) (μ : YoungDiagram)
    (h : ∀ i j, (i, j) ∈ μ ↔ if j ∈ w then (i, j) ∈ E.shape else (i, j) ∈ D.shape) :
    PaintedYoungDiagram where
  shape := μ
  paint i j := if j ∈ w then E.paint i j else D.paint i j
  paint_outside i j hn := by
    rw [h] at hn
    by_cases hj : j ∈ w
    · rw [if_pos hj, E.paint_outside i j (by simpa [hj] using hn)]
    · rw [if_neg hj, D.paint_outside i j (by simpa [hj] using hn)]

private def Common (D E : PaintedYoungDiagram) : Prop :=
  ∀ i j, ((i, j) ∈ D.shape ∧ D.paint i j = .dot) ↔ ((i, j) ∈ E.shape ∧ E.paint i j = .dot)

private theorem valid_mix {s D E} (hd : Valid s D) (he : Valid s E) (hc : Common D E)
    {w μ} (hm : ∀ i j, (i, j) ∈ μ ↔ if j ∈ w then (i, j) ∈ E.shape else (i, j) ∈ D.shape) :
    Valid s (mix D E w μ hm) := by
  constructor
  · intro i j
    by_cases hj : j ∈ w
    · simpa [mix, hj] using he.sym i j
    · simpa [mix, hj] using hd.sym i j
  · intro i k j hik hk
    change (k, j) ∈ μ at hk
    rw [hm] at hk
    by_cases hj : j ∈ w
    · simpa [mix, hj] using he.vert i k j hik (by simpa [hj] using hk)
    · simpa [mix, hj] using hd.vert i k j hik (by simpa [hj] using hk)
  · intro i j k hj hk hn
    change (i, k) ∈ μ at hk
    rw [hm] at hk
    by_cases ht : k ∈ w
    · have h₁ : (i, k) ∈ E.shape := by simpa [ht] using hk
      have h₂ := he.before i j k hj h₁ (by simpa [mix, ht] using hn)
      have h₃ := ((hc i j).mpr ⟨E.shape.up_left_mem le_rfl hj.le h₁, h₂⟩).2
      simp [mix, h₂, h₃]
    · have h₁ : (i, k) ∈ D.shape := by simpa [ht] using hk
      have h₂ := hd.before i j k hj h₁ (by simpa [mix, ht] using hn)
      have h₃ := ((hc i j).mp ⟨D.shape.up_left_mem le_rfl hj.le h₁, h₂⟩).2
      simp [mix, h₂, h₃]
  · intro j i k hi hk
    by_cases hj : j ∈ w
    · exact he.once j i k (by simpa [mix, hj] using hi) (by simpa [mix, hj] using hk)
    · exact hd.once j i k (by simpa [mix, hj] using hi) (by simpa [mix, hj] using hk)

private def assemble (D E : PaintedYoungDiagram)
    (hd : Valid .L D) (he : Valid .R E) (hc : Common D E) : PBP := by
  have ld (i j : ℕ) : D.paint i j ≠ .d := by
    intro h
    have ha := hd.sym i j
    rw [h] at ha
    exact absurd ha (by decide)
  have lr (i j : ℕ) : D.paint i j ≠ .r := by
    intro h
    have ha := hd.sym i j
    rw [h] at ha
    exact absurd ha (by decide)
  have rc (i j : ℕ) : E.paint i j ≠ .c := by
    intro h
    have ha := he.sym i j
    rw [h] at ha
    exact absurd ha (by decide)
  have rs (i j : ℕ) : E.paint i j ≠ .s := by
    intro h
    have ha := he.sym i j
    rw [h] at ha
    exact absurd ha (by decide)
  refine ⟨.M, D, E, fun i j _ ↦ hd.sym i j, fun i j _ ↦ he.sym i j,
    hc, hd.mono, he.mono, ?_, ?_, hd.once, ?_, ?_, he.once⟩
  · intro i s t j k hj hk
    cases s <;> cases t
    · exact ⟨rfl, hd.row i j k hj hk⟩
    · exact (rs _ _ hk).elim
    · exact (rs _ _ hj).elim
    · exact (rs _ _ hj).elim
  · intro i s t j k hj hk
    cases s <;> cases t
    · exact (lr _ _ hj).elim
    · exact (lr _ _ hj).elim
    · exact (lr _ _ hk).elim
    · exact ⟨rfl, he.row i j k hj hk⟩
  · exact fun j i _ hi _ ↦ (rc i j hi).elim
  · exact fun j i _ hi _ ↦ (ld i j hi).elim

/-- Shape change that exchanges column j precisely at the indices in w. -/
structure Rel (P Q P' Q' : YoungDiagram) (w : PPSet) : Prop where
  left : ∀ i j, (i, j) ∈ P' ↔ if j ∈ w then (i, j) ∈ Q else (i, j) ∈ P
  right : ∀ i j, (i, j) ∈ Q' ↔ if j ∈ w then (i, j) ∈ P else (i, j) ∈ Q

variable {P Q P' Q' : YoungDiagram} {w : PPSet}

theorem Rel.symm (r : Rel P Q P' Q' w) : Rel P' Q' P Q w := by
  constructor <;> intro i j <;> by_cases h : j ∈ w <;> simp [r.left, r.right, h]

/-- Swap all selected columns and translate their symbols. -/
def move (r : Rel P Q P' Q' w) (t : PBPSet .M P Q) : PBPSet .M P' Q' := by
  let τ := t.val
  have hγ : τ.γ = .M := t.prop.1
  have hp : τ.P.shape = P := t.prop.2.1
  have hq : τ.Q.shape = Q := t.prop.2.2
  have hl : Valid .L τ.P := valid_of
    (fun i j h ↦ hγ ▸ τ.sym_P i j h) τ.mono_P
    (fun i j k h₁ h₂ ↦ (τ.row_s i .L .L j k h₁ h₂).2) τ.col_c_P
  have hr : Valid .R τ.Q := valid_of
    (fun i j h ↦ hγ ▸ τ.sym_Q i j h) τ.mono_Q
    (fun i j k h₁ h₂ ↦ (τ.row_r i .R .R j k h₁ h₂).2) τ.col_d_Q
  have h₁ (i j : ℕ) : (i, j) ∈ P' ↔
      if j ∈ w then (i, j) ∈ (tr τ.Q).shape else (i, j) ∈ τ.P.shape := by
    simpa [tr, hp, hq] using r.left i j
  have h₂ (i j : ℕ) : (i, j) ∈ Q' ↔
      if j ∈ w then (i, j) ∈ (tr τ.P).shape else (i, j) ∈ τ.Q.shape := by
    simpa [tr, hp, hq] using r.right i j
  have hc : Common τ.P (tr τ.Q) := by
    intro i j
    simpa [tr, DRCSymbol.translateM_eq_dot_iff] using τ.dot_match i j
  have hc' : Common τ.Q (tr τ.P) := by
    intro i j
    simpa [tr, DRCSymbol.translateM_eq_dot_iff] using (τ.dot_match i j).symm
  let l := mix τ.P (tr τ.Q) w P' h₁
  let u := mix τ.Q (tr τ.P) w Q' h₂
  have hcommon : Common l u := by
    intro i j
    by_cases hj : j ∈ w
    · simpa [l, u, mix, tr, r.left, r.right, hj, DRCSymbol.translateM_eq_dot_iff, hp, hq]
        using (τ.dot_match i j).symm
    · simpa [l, u, mix, r.left, r.right, hj, hp, hq] using τ.dot_match i j
  exact ⟨assemble l u (valid_mix hl hr.tr_valid hc h₁)
    (valid_mix hr hl.tr_valid hc' h₂) hcommon, rfl, rfl, rfl⟩

theorem move_P (r : Rel P Q P' Q' w) (t : PBPSet .M P Q) (i j : ℕ) :
    (move r t).val.P.paint i j =
      if j ∈ w then (t.val.Q.paint i j).translateM else t.val.P.paint i j := rfl

theorem move_Q (r : Rel P Q P' Q' w) (t : PBPSet .M P Q) (i j : ℕ) :
    (move r t).val.Q.paint i j =
      if j ∈ w then (t.val.P.paint i j).translateM else t.val.Q.paint i j := rfl

theorem move_move (r : Rel P Q P' Q' w) (t : PBPSet .M P Q) :
    move r.symm (move r t) = t := by
  apply Subtype.ext
  apply PBP.ext'' (by exact (move _ _).prop.1.trans t.prop.1.symm)
  · apply PaintedYoungDiagram.ext' ((move _ _).prop.2.1.trans t.prop.2.1.symm)
    funext i j
    by_cases hj : j ∈ w <;> simp [move_P, move_Q, hj]
  · apply PaintedYoungDiagram.ext' ((move _ _).prop.2.2.trans t.prop.2.2.symm)
    funext i j
    by_cases hj : j ∈ w <;> simp [move_P, move_Q, hj]

def equiv (r : Rel P Q P' Q' w) : PBPSet .M P Q ≃ PBPSet .M P' Q' where
  toFun := move r
  invFun := move r.symm
  left_inv := move_move r
  right_inv := move_move r.symm

end SwapM

/-- The simultaneous swap condition holds for the shapes attached to any
choice of indices. Columns at different indices never interact in (8.9). -/
theorem shapes_M_swap (dp : DualPart) (wp : PPSet) :
    SwapM.Rel (shapes dp .M ∅).1 (shapes dp .M ∅).2
      (shapes dp .M wp).1 (shapes dp .M wp).2 wp := by
  constructor <;> intro i j <;>
    have h₁ := shapes_pair dp .M wp j <;>
    have h₂ := shapes_pair dp .M ∅ j <;>
    by_cases hj : j ∈ wp <;>
    simp [pairHeights, leftSlot, rightSlot, oddRows, hj] at h₁ h₂ <;>
    simp [YoungDiagram.mem_iff_lt_colLen, hj, h₁, h₂]

/-- All M-type painting sets are explicitly equivalent to the special one. -/
def pairShiftM (dp : DualPart) (wp : PPSet) :
    Paintings dp .M ∅ ≃ Paintings dp .M wp :=
  SwapM.equiv (shapes_M_swap dp wp)

theorem card_paintings_M (dp : DualPart) (wp : PPSet) :
    Fintype.card (Paintings dp .M wp) = Fintype.card (Paintings dp .M ∅) :=
  (Fintype.card_congr (pairShiftM dp wp)).symm

/-- Proposition 10.2 for M, at every signature and for all selections. -/
theorem prop_10_2_M {dp : DualPart} (hg : GoodParity dp .M)
    {wp : PPSet} (hw : wp ∈ selections dp .M) (pq : ℕ × ℕ) :
    cardAtSignature dp .M wp pq = cardAtSignature dp .M ∅ pq := by
  have he : ∅ ∈ selections dp .M := Finset.mem_powerset.mpr (Finset.empty_subset _)
  rw [cardAtSignature_CM (.inr rfl) hg hw, cardAtSignature_CM (.inr rfl) hg he,
    card_paintings_M]

/-- Count the disjoint union of the signature fibers once each fiber has
been identified in cardinality with the one at the empty selection. -/
theorem cardAtSignature_sum {dp : DualPart} {γ : RootType} {pq : ℕ × ℕ}
    (he : ∀ wp ∈ selections dp γ, cardAtSignature dp γ wp pq = cardAtSignature dp γ ∅ pq) :
    ∑ wp ∈ selections dp γ, cardAtSignature dp γ wp pq =
      2 ^ (primitivePairs dp γ).card * cardAtSignature dp γ ∅ pq := by
  rw [Finset.sum_congr rfl he, Finset.sum_const, card_selections, smul_eq_mul]

theorem prop_10_2_M_sum {dp : DualPart} (hg : GoodParity dp .M) (pq : ℕ × ℕ) :
    ∑ wp ∈ selections dp .M, cardAtSignature dp .M wp pq =
      2 ^ (primitivePairs dp .M).card * cardAtSignature dp .M ∅ pq :=
  cardAtSignature_sum (fun _ hw ↦ prop_10_2_M hg hw pq)

theorem prop_10_2_first_sum {dp : DualPart} {γ : RootType} (hc : γ = .C ∨ γ = .M)
    (hg : GoodParity dp γ) (h : primitivePairs dp γ ⊆ {0}) (pq : ℕ × ℕ) :
    ∑ wp ∈ selections dp γ, cardAtSignature dp γ wp pq =
      2 ^ (primitivePairs dp γ).card * cardAtSignature dp γ ∅ pq :=
  cardAtSignature_sum (fun _ hw ↦ prop_10_2_first hc hg h hw pq)

end DualPart

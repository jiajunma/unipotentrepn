import CombUnipotent.Orbit.Collapse

/-!
# Induction with an arbitrary nilpotent orbit on GL

The raw partition adds twice each row of the GL partition to the
corresponding classical row, with implicit zeros. It is convenient
to implement this by merging columns. The geometric identification
with the classical collapse is proved in FullInduction and FullLevi.
-/

namespace BMSZ.Orbit

variable {xs ys zs : DualPart} {o : Bool} {k : ℕ}

/-- Sorted union with two copies of the GL columns. -/
def glRaw (xs bs : DualPart) := (xs ++ bs ++ bs).mergeSort (· ≥ ·)

theorem glRaw_sorted (xs bs : DualPart) : (glRaw xs bs).SortedGE :=
  List.sortedGE_mergeSort

theorem glRaw_perm (xs bs : DualPart) : (glRaw xs bs).Perm (xs ++ bs ++ bs) :=
  List.mergeSort_perm _ _

theorem glRaw_sum (xs bs : DualPart) : (glRaw xs bs).sum = xs.sum + 2 * bs.sum := by
  rw [(glRaw_perm xs bs).sum_eq,List.sum_append,List.sum_append]
  omega

theorem glRaw_width (xs bs : DualPart) (r : ℕ) :
    width (glRaw xs bs) r = width xs r + 2 * width bs r := by
  unfold width
  rw [(glRaw_perm xs bs).countP_eq,List.countP_append,List.countP_append]
  omega

theorem glRaw_rows (h : xs.SortedGE) (hb : ys.SortedGE) (r : ℕ) :
    (diagram (glRaw xs ys) (glRaw_sorted xs ys)).rowLen r =
      (diagram xs h).rowLen r + 2 * (diagram ys hb).rowLen r := by
  simp only [row_diagram, glRaw_width]

theorem glRaw_pos (h : ∀ x ∈ xs, 0 < x) (hb : ∀ y ∈ ys, 0 < y) :
    ∀ z ∈ glRaw xs ys, 0 < z := by
  intro z hz
  have := (glRaw_perm xs ys).mem_iff.mp hz
  simp only [List.mem_append] at this
  rcases this with (ha | ha) | ha
  · exact h _ ha
  · exact hb _ ha
  · exact hb _ ha

theorem glRaw_nil (h : xs.SortedGE) : glRaw xs [] = xs := by
  simp only [glRaw,List.append_nil,List.mergeSort_eq_self _ h.pairwise]

theorem glRaw_step (xs : DualPart) (k : ℕ) (bs : DualPart) :
    (glRaw xs (k :: bs)).Perm (k :: k :: glRaw xs bs) := by
  apply (glRaw_perm xs _).trans
  apply List.perm_middle.trans
  apply List.Perm.cons
  apply (List.perm_middle.append_right bs).trans
  exact List.Perm.cons _ (glRaw_perm xs bs).symm

def glInduce (o : Bool) (xs bs : DualPart) := collapse o (glRaw xs bs)

theorem glInduce_spec (h : Partition o xs) (bs : DualPart) :
    IsCollapse o (glRaw xs bs) (glInduce o xs bs) := by
  apply collapse_spec (glRaw_sorted xs bs)
  rintro rfl
  have he : xs.sum % 2 = 0 := h.even 0 rfl
  rw [glRaw_sum]
  omega

theorem glInduce_size (h : Partition o xs) (bs : DualPart) :
    (glInduce o xs bs).sum = xs.sum + 2 * bs.sum :=
  (glInduce_spec h bs).size.trans (glRaw_sum _ _)

theorem glInduce_nil (h : Partition o xs) : glInduce o xs [] = xs := by
  rw [glInduce,glRaw_nil h.sorted,collapse_fixed h]

/-- Equality of all row lengths determines all padded column heights. -/
theorem columns_of_width (h : xs.SortedGE) (g : ys.SortedGE)
    (he : ∀ i, width xs i = width ys i) (j : ℕ) :
    xs.getD j 0 = ys.getD j 0 := by
  apply eq_of_forall_lt_iff
  intro i
  rw [← width_iff h, ← width_iff g, he]

theorem dominates_of_columns (he : ∀ j, xs.getD j 0 = ys.getD j 0) :
    Dominates xs ys := by
  intro j
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    have hs (l : DualPart) : (l.take (j+1)).sum = (l.take j).sum + l.getD j 0 := by
      rw [List.take_add_one,List.sum_append,List.getD_eq_getElem?_getD]
      cases l[j]? <;> rfl
    rw [hs,hs,he]
    omega

theorem IsCollapse.change_raw (h : IsCollapse o xs zs)
    (hm : xs.sum = ys.sum) (he : ∀ j, xs.getD j 0 = ys.getD j 0) :
    IsCollapse o ys zs := by
  have hf := dominates_of_columns he
  have hg := dominates_of_columns fun i ↦ (he i).symm
  exact ⟨h.valid,h.size.trans hm,fun j ↦ (hg j).trans (h.below j),
    fun l hl hs hd ↦ h.greatest l hl (hs.trans hm.symm) fun j ↦ (hf j).trans (hd j)⟩

/-- A zero orbit on GL(k) has one column of height k. This verifies
agreement of the general rule with the three-column calculation of §9.6. -/
theorem glInduce_zero (h : Partition o xs) (hp : 0 < k) (hk : second xs ≤ k) :
    diagram (glInduce o xs [k]) (glInduce_spec h [k]).valid.sorted =
      diagram (induce o k xs) (induce_partition hp h hk).sorted := by
  apply (glInduce_spec h [k]).unique_diagram
  apply (induce_isCollapse h hp hk).change_raw
  · simp [inserted_size,glRaw_sum]
  · apply columns_of_width (before_sorted h.sorted hk) (glRaw_sorted _ _)
    intro i
    rw [before_rows,glRaw_width,width_cons]
    simp [width]

end BMSZ.Orbit

import CombUnipotent.CountingProof.CMDescent
import CombUnipotent.CountingProof.LegacyFill

/-!
# The first-pair inverse branches of standalone.py

Columns are finite words, with the empty word for a missing column.  We
compare the string operations before descent, including every untouched
column, to the equivalence with the first selection erased.
-/

namespace BMSZ.Counting.LegacyTwist

open DualPart DualPart.Counting LegacyFill

abbrev Word := List DRCSymbol
abbrev Columns := ℕ → Word

def read (t : PBP) : Columns × Columns := (column t.P, column t.Q)

/-- Python's simultaneous translation by c↔d, r↔s. -/
def tr : DRCSymbol → DRCSymbol
  | .c => .d
  | .d => .c
  | .r => .s
  | .s => .r
  | .dot => .dot

theorem tr_eq (x : DRCSymbol) : tr x = x.translateM := by cases x <;> rfl

def twistM (a : Columns × Columns) : Columns × Columns :=
  (fun j ↦ if j = 0 then (a.2 0).map tr else a.1 j,
   fun j ↦ if j = 0 then (a.1 0).map tr else a.2 j)

/-- The three words rewritten in lines 1031–1051. The auxiliary default
only totalizes indexing. Every access reached on a legal input is in range. -/
def wordsC (f g h : Word) : Word × Word × Word :=
  let l := f.length - h.length - 2
  if f.getD (f.length - 2) .dot = .c then
    if 0 < h.length ∧ f.getD (h.length - 1) .dot = .r then
      (f.take (h.length - 1) ++ [.c, .d], g, h ++ List.replicate (l+1) .s)
    else
      (f.take h.length ++ [.dot], g, h ++ [.dot] ++ List.replicate l .s)
  else if h.length + 1 = g.length ∧ g.getD (g.length - 1) .dot = .c ∧
      f.getD (f.length - 1) .dot = .d then
    (f.take h.length ++ [.dot], g.take h.length ++ [.r],
     h ++ [.dot] ++ List.replicate l .s)
  else
    (f.take h.length ++ [f.getD (f.length - 1) .dot], g, h ++ List.replicate (l+1) .s)

def twistC (a : Columns × Columns) : Columns × Columns :=
  let w := wordsC (a.1 0) (a.1 1) (a.2 0)
  (fun j ↦ if j = 0 then w.1 else if j = 1 then w.2.1 else a.1 j,
   fun j ↦ if j = 0 then w.2.2 else a.2 j)

variable {D E : PaintedYoungDiagram} {j k n : ℕ}

@[simp] theorem column_length (D : PaintedYoungDiagram) (j : ℕ) :
    (column D j).length = D.shape.colLen j := by simp [column]

theorem column_get (h : k < (column D j).length) :
    (column D j)[k] = D.paint k j := by simp [column]

theorem column_getD (h : k < D.shape.colLen j) :
    (column D j).getD k .dot = D.paint k j := by
  have hk : k < (column D j).length := by simpa
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some, column_get]

theorem column_eq (h : D.shape.colLen j = E.shape.colLen j)
    (he : ∀ i, i < D.shape.colLen j → D.paint i j = E.paint i j) :
    column D j = column E j := by
  apply List.ext_getElem
  · simpa
  intro i hi hi'
  rw [column_get, column_get]
  exact he i (by simpa using hi)

theorem take_eq (hd : k ≤ D.shape.colLen j) (he : k ≤ E.shape.colLen j)
    (h : ∀ i, i < k → D.paint i j = E.paint i j) :
    (column D j).take k = (column E j).take k := by
  apply List.ext_getElem
  · simp [min_eq_left hd, min_eq_left he]
  intro i hi hi'
  rw [List.getElem_take, List.getElem_take, column_get, column_get]
  exact h i (by simpa [min_eq_left hd] using hi)

theorem take_snoc (hk : k < D.shape.colLen j) :
    (column D j).take (k + 1) = (column D j).take k ++ [D.paint k j] := by
  have hk' : k < (column D j).length := by simpa
  rw [List.take_add_one, List.getElem?_eq_getElem hk', column_get]
  rfl

theorem column_snoc (h : D.shape.colLen j = k+1) :
    column D j = (column D j).take k ++ [D.paint k j] := by
  have hl : (column D j).length = k+1 := by simpa
  simpa only [← hl, List.take_length] using
    (take_snoc (D := D) (j := j) (k := k) (by omega))

theorem column_suffix (x : DRCSymbol) (hl : D.shape.colLen j = k + n)
    (hx : ∀ i, k ≤ i → i < D.shape.colLen j → D.paint i j = x) :
    column D j = (column D j).take k ++ List.replicate n x := by
  have htake : ((column D j).take k).length = k := by simp [hl]
  apply List.ext_getElem
  · simp [htake, hl]
  intro i hi hi'
  by_cases hi₀ : i < k
  · rw [List.getElem_append_left (by omega), List.getElem_take]
  rw [List.getElem_append_right (by omega), List.getElem_replicate, column_get]
  exact hx i (by omega) (by simpa using hi)

/-- Filtering the empty words implements reg_drc. -/
def reg (n : ℕ) (a : Columns) : List Word :=
  ((List.range n).map a).filter (· != [])

theorem reg_eq (D : PaintedYoungDiagram) (n : ℕ) (hn : D.shape.rowLen 0 ≤ n) :
    reg n (column D) = (List.range (D.shape.rowLen 0)).map (column D) := by
  let b := D.shape.rowLen 0
  have hb (j : ℕ) : 0 < (column D j).length ↔ j < b := by
    rw [column_length, ← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]
  have hr : List.range n = List.range b ++ (List.range (n-b)).map (fun i ↦ b+i) := by
    simpa [Nat.add_sub_of_le (show b ≤ n from hn)] using @List.range_add b (n-b)
  unfold reg
  rw [hr, List.map_append, List.filter_append]
  have hs : (((List.range b).map (column D)).filter (· != [])) =
      (List.range b).map (column D) := by
    apply List.filter_eq_self.mpr
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    have := List.ne_nil_of_length_pos ((hb j).2 (List.mem_range.mp hj))
    simp [this]
  rw [hs]
  suffices ((((List.range (n-b)).map (fun i ↦ b+i)).map (column D)).filter
      (· != [])) = [] by rw [this, List.append_nil]
  apply List.filter_eq_nil_iff.mpr
  intro x hx
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
  have he : column D (b+i) = [] :=
    List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos (by rw [hb]; omega))
  simp [he]

private theorem map_tr (h : D.shape.colLen 0 = E.shape.colLen 0)
    (he : ∀ i, D.paint i 0 = (E.paint i 0).translateM) :
    column D 0 = (column E 0).map tr := by
  simp [column, h, he, List.map_map, Function.comp_def, tr_eq]

variable {dp : DualPart} {w : PPSet}

/-- The first-column swap followed by simultaneous character translation
agrees on all columns, even when one of the two first words is empty. -/
theorem twistM_eq (hg : GoodParity dp .M) (hw : w ∈ selections dp .M)
    (hz : 0 ∈ w) (t : Paintings dp .M w) :
    read (undoCM (b := true) hg hw t).val = twistM (read t.val) := by
  unfold undoCM
  rw [dite_eq_left hz]
  let r := swapM_first dp hz
  let u := SwapM.move r t
  change read u.val = _
  obtain ⟨hP,hQ⟩ := shapeShiftM_swap dp w hz
  apply Prod.ext <;> funext j
  · change column u.val.P j = if j = 0 then _ else _
    split
    · subst j
      apply map_tr
      · rw [u.property.2.1, t.property.2.2, hP]
      · intro i; simp [u, SwapM.move_P]
    · apply column_eq
      · rw [u.property.2.1, t.property.2.1]
        exact (shapes_pair_congr dp .M (u := w.erase 0) (v := w) (k := j)
          (by simp_all only [Finset.mem_erase, ne_eq, not_false_eq_true, true_and])).1
      · intro i _; simp_all only [u, SwapM.move_P, Finset.mem_singleton, ↓reduceIte]
  · change column u.val.Q j = if j = 0 then _ else _
    split
    · subst j
      apply map_tr
      · rw [u.property.2.2, t.property.2.1, hQ]
      · intro i; simp [u, SwapM.move_Q]
    · apply column_eq
      · rw [u.property.2.2, t.property.2.2]
        exact (shapes_pair_congr dp .M (u := w.erase 0) (v := w) (k := j)
          (by simp_all only [Finset.mem_erase, ne_eq, not_false_eq_true, true_and])).2
      · intro i _; simp_all only [u, SwapM.move_Q, Finset.mem_singleton, ↓reduceIte]

end BMSZ.Counting.LegacyTwist

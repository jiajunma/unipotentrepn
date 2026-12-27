import CombUnipotent.CountingProof.LegacyStrips
import CombUnipotent.CountingProof.LegacyDigitsColumns

/-! # Actual column indices deleted by the suffix iterator -/

namespace BMSZ.Counting.LegacyFill
open TypeA LegacyDigits

variable {P : YoungDiagram} {i j : ℕ}

def block (P : YoungDiagram) (i : ℕ) : List ℕ :=
  List.range' (P.rowLen (i+1)) (TypeA.multiplicity P i)

def blocks (P : YoungDiagram) (n : ℕ) : Groups :=
  (List.ofFn fun i : Fin n ↦ block P i).reverse

def groups (P : YoungDiagram) := blocks P (P.colLen 0)

theorem block_bounds (P : YoungDiagram) (i j k : ℕ) :
    j ∈ (block P i).drop k ↔ P.rowLen (i+1) + k ≤ j ∧ j < P.rowLen i := by
  simp only [block,List.drop_range',List.mem_range',Nat.one_mul,Nat.mul_one,TypeA.multiplicity]
  constructor
  · rintro ⟨l,hl,rfl⟩
    omega
  · rintro ⟨ha,hb⟩
    exact ⟨j - (P.rowLen (i+1) + k), by omega, by omega⟩

theorem mem_block : j ∈ block P i ↔ P.colLen j = i+1 := by
  have he (a : ℕ) : j < P.rowLen a ↔ a < P.colLen j :=
    (YoungDiagram.mem_iff_lt_rowLen).symm.trans YoungDiagram.mem_iff_lt_colLen
  rw [← List.drop_zero (l := block P i), block_bounds, Nat.add_zero, ← not_lt, he, he]
  omega

theorem flatten_blocks (P : YoungDiagram) (n : ℕ) :
    (blocks P n).flatten = List.range' (P.rowLen n) (P.rowLen 0 - P.rowLen n) := by
  induction n with
  | zero => simp [blocks]
  | succ n ih =>
    have he : blocks P (n+1) = block P n :: blocks P n := by
      unfold blocks
      rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append]
      rfl
    rw [he, List.flatten_cons, ih, block, TypeA.multiplicity]
    have ha := P.rowLen_anti n (n+1) (Nat.le_succ _)
    have hb := P.rowLen_anti 0 n (Nat.zero_le _)
    convert @List.range'_append_1 (P.rowLen (n+1)) (P.rowLen n - P.rowLen (n+1))
      (P.rowLen 0 - P.rowLen n) using 2
    all_goals
      congr 1
      omega

theorem flatten_groups (P : YoungDiagram) : (groups P).flatten = List.range (P.rowLen 0) := by
  rw [groups, flatten_blocks, row_zero le_rfl, Nat.sub_zero, List.range_eq_range']

theorem sizes_groups (P : YoungDiagram) : sizes (groups P) = (bounds P).reverse := by
  simp [sizes, groups, blocks, List.map_ofFn, Function.comp_def, block, bounds]

theorem selected_groups (t : {l : List ℕ // l ∈ cDigits (bounds P).reverse}) (j : ℕ) :
    j ∈ select (groups P) t.val ↔
      ∃ i : Fin (P.colLen 0), j ∈ (block P i).drop (t.val.reverse[i.val]?.getD 0) := by
  have ht : t.val.length = P.colLen 0 := by
    simpa using (mem_cDigits.mp t.prop).length_eq
  have hg : (groups P).length = t.val.length := by simp [groups,blocks,ht]
  have he : (tails (groups P) t.val).reverse =
      List.ofFn fun i : Fin (P.colLen 0) ↦
        (block P i).drop (t.val.reverse[i.val]?.getD 0) := by
    rw [tails,List.reverse_zipWith hg,groups,blocks,List.reverse_reverse]
    apply List.ext_getElem
    · simp [ht]
    · intro i hi hj
      have hz : i < t.val.reverse.length := by simpa [ht] using hj
      rw [List.getElem_zipWith, List.getElem_ofFn, List.getElem_ofFn]
      simp [List.getElem?_eq_getElem hz]
  rw [select, List.mem_flatten]
  simp_rw [← List.mem_reverse (as := tails (groups P) t.val), he, List.mem_ofFn]
  constructor
  · rintro ⟨a,⟨i,rfl⟩,ha⟩
    exact ⟨i,ha⟩
  · rintro ⟨i,hi⟩
    exact ⟨_,⟨i,rfl⟩,hi⟩

theorem selected_iff (t : {l : List ℕ // l ∈ cDigits (bounds P).reverse}) (j : ℕ) :
    j ∈ select (groups P) t.val ↔ (cStep P t).val.colLen j < P.colLen j := by
  rw [selected_groups]
  simp_rw [block_bounds, ← cStep_rows]
  have he (T : YoungDiagram) (i : ℕ) : j < T.rowLen i ↔ i < T.colLen j :=
    YoungDiagram.mem_iff_lt_rowLen.symm.trans YoungDiagram.mem_iff_lt_colLen
  constructor
  · rintro ⟨i,hi,hj⟩
    rw [← not_lt,he] at hi
    rw [he] at hj
    omega
  · intro h
    have hp := P.colLen_anti 0 j (Nat.zero_le _)
    refine ⟨⟨(cStep P t).val.colLen j, by omega⟩,?_⟩
    rw [← not_lt, he, he]
    exact ⟨lt_irrefl _,h⟩

/-- Subtract one precisely at the positions yielded by the iterator. -/
theorem cStep_cols (t : {l : List ℕ // l ∈ cDigits (bounds P).reverse}) (j : ℕ) :
    (cStep P t).val.colLen j =
      if j ∈ select (groups P) t.val then P.colLen j - 1 else P.colLen j := by
  have ha := (cStep P t).prop j
  rw [if_congr (selected_iff t j) rfl rfl]
  split <;> omega

theorem indices_nodup (P : YoungDiagram) : (cIndices (groups P)).Nodup :=
  nodup_cIndices (by rw [flatten_groups]; exact List.nodup_range)

end BMSZ.Counting.LegacyFill

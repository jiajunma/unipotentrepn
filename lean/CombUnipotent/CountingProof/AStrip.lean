import CombUnipotent.CountingProof.LayerCuts
import CombUnipotent.Orbit.Mixed

/-! # A single strip and independent multiplicities, Counting (7.8)

The input μ is the transpose of the dual partition. A strip is the
remaining diagram after removing at most one box from each column.
The coordinate in row i counts the removed boxes in that row.
-/

namespace BMSZ.TypeA

abbrev Strip (μ : YoungDiagram) :=
  {ν : YoungDiagram // ∀ j, ν.colLen j ≤ μ.colLen j ∧ μ.colLen j ≤ ν.colLen j + 1}

variable {μ ν : YoungDiagram} {i j : ℕ}

theorem strip_iff :
    (∀ j, ν.colLen j ≤ μ.colLen j ∧ μ.colLen j ≤ ν.colLen j + 1) ↔
    ∀ i, μ.rowLen (i+1) ≤ ν.rowLen i ∧ ν.rowLen i ≤ μ.rowLen i := by
  constructor
  · intro h i
    constructor
    · refine le_of_forall_lt fun j hj ↦ ?_
      rw [← YoungDiagram.mem_iff_lt_rowLen,YoungDiagram.mem_iff_lt_colLen] at hj ⊢
      have := h j
      omega
    · refine le_of_forall_lt fun j hj ↦ ?_
      rw [← YoungDiagram.mem_iff_lt_rowLen,YoungDiagram.mem_iff_lt_colLen] at hj ⊢
      exact hj.trans_le (h j).1
  · intro h j
    constructor
    · refine le_of_forall_lt fun i hi ↦ ?_
      rw [← YoungDiagram.mem_iff_lt_colLen,YoungDiagram.mem_iff_lt_rowLen] at hi ⊢
      exact hi.trans_le (h i).2
    · refine le_of_forall_lt fun i hi ↦ ?_
      cases i with
      | zero => exact Nat.succ_pos _
      | succ i =>
        rw [Nat.succ_lt_succ_iff]
        rw [← YoungDiagram.mem_iff_lt_colLen,YoungDiagram.mem_iff_lt_rowLen] at hi ⊢
        exact hi.trans_le (h i).1

theorem row_zero (hi : μ.colLen 0 ≤ i) : μ.rowLen i = 0 := by
  by_contra! ha
  have hx := Nat.pos_of_ne_zero ha
  rw [← YoungDiagram.mem_iff_lt_rowLen,YoungDiagram.mem_iff_lt_colLen] at hx
  omega

def multiplicity (μ : YoungDiagram) (i : ℕ) := μ.rowLen i - μ.rowLen (i+1)

abbrev CutsA (μ : YoungDiagram) :=
  (i : Fin (μ.colLen 0)) → Fin (multiplicity μ i + 1)

namespace Strip

theorem row (s : Strip μ) (i : ℕ) :
    μ.rowLen (i+1) ≤ s.val.rowLen i ∧ s.val.rowLen i ≤ μ.rowLen i :=
  strip_iff.mp s.property i

def sizes (s : Strip μ) : CutsA μ := fun i ↦
  ⟨μ.rowLen i - s.val.rowLen i,by unfold multiplicity; have := s.row i; omega⟩

end Strip

namespace CutsA

def keep (t : CutsA μ) (i : ℕ) : ℕ :=
  if hi : i < μ.colLen 0 then μ.rowLen i - t ⟨i,hi⟩ else 0

theorem bounds (t : CutsA μ) (i : ℕ) :
    μ.rowLen (i+1) ≤ t.keep i ∧ t.keep i ≤ μ.rowLen i := by
  rw [keep]
  split
  · next h =>
    have := (t ⟨i,h⟩).isLt
    simp only [multiplicity] at this
    have := μ.rowLen_anti i (i+1) (by omega)
    omega
  · next h => rw [row_zero (by omega : μ.colLen 0 ≤ i+1)]; omega

theorem anti (t : CutsA μ) : Antitone t.keep :=
  antitone_nat_of_succ_le fun i ↦ (t.bounds (i+1)).2.trans (t.bounds i).1

def shape (t : CutsA μ) : YoungDiagram where
  cells := μ.cells.filter fun c ↦ c.2 < t.keep c.1
  isLowerSet := by
    intro ⟨i,j⟩ ⟨k,l⟩ h he
    simp only [Finset.mem_coe,Finset.mem_filter] at he ⊢
    obtain ⟨ha,hb⟩ := Prod.mk_le_mk.mp h
    exact ⟨μ.isLowerSet h he.1,(hb.trans_lt he.2).trans_le (t.anti ha)⟩

@[simp] theorem shape_row (t : CutsA μ) (i : ℕ) : t.shape.rowLen i = t.keep i := by
  apply eq_of_forall_lt_iff
  intro j
  rw [← YoungDiagram.mem_iff_lt_rowLen]
  change (i,j) ∈ μ.cells.filter (fun c ↦ c.2 < t.keep c.1) ↔ _
  rw [Finset.mem_filter,YoungDiagram.mem_cells,YoungDiagram.mem_iff_lt_rowLen]
  exact and_iff_right_of_imp fun h ↦ h.trans_le (t.bounds i).2

def strip (t : CutsA μ) : Strip μ :=
  ⟨t.shape,strip_iff.mpr fun i ↦ by simpa using t.bounds i⟩

theorem sizes_strip (t : CutsA μ) : t.strip.sizes = t := by
  funext i
  apply Fin.ext
  change μ.rowLen i - t.shape.rowLen i = _
  rw [shape_row,keep,dite_eq_left i.isLt]
  have := (t i).isLt
  unfold multiplicity at this
  simp only [Fin.eta]
  omega

end CutsA

theorem Strip.strip_sizes (s : Strip μ) : s.sizes.strip = s := by
  have he (i : ℕ) : s.sizes.shape.rowLen i = s.val.rowLen i := by
    rw [CutsA.shape_row,CutsA.keep]
    have h := s.row i
    split
    · simp only [Strip.sizes]; omega
    · next hn => have := row_zero (le_of_not_gt hn); omega
  apply Subtype.ext
  change s.sizes.shape = s.val
  ext ⟨i,j⟩
  simp [YoungDiagram.mem_iff_lt_rowLen,he]

def stripEquiv (μ : YoungDiagram) : Strip μ ≃ CutsA μ :=
  ⟨Strip.sizes,CutsA.strip,Strip.strip_sizes,CutsA.sizes_strip⟩

theorem strip_card (μ : YoungDiagram) :
    Nat.card (Strip μ) = ∏ i : Fin (μ.colLen 0), (multiplicity μ i + 1) := by
  rw [Nat.card_congr (stripEquiv μ),Nat.card_eq_fintype_card]
  simp [CutsA,Fintype.card_pi]

end BMSZ.TypeA

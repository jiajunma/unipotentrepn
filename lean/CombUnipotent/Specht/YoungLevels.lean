import CombUnipotent.Specht.SpechtClassification
import CombUnipotent.Specht.Strips

/-! # Finite levels and strips of the Young lattice -/

noncomputable section

namespace BMSZ.Counting.Pieri
open OAI.Saxl Finset
open scoped Classical
variable {P Q R S : YoungDiagram} {a b n : ℕ}

def level (n : ℕ) := (univ : Finset (Nat.Partition n)).image partitionDiagram

theorem partition_of_card (h : P.card = n) :
    ∃ p : Nat.Partition n, partitionDiagram p = P := by
  let p : Nat.Partition n :=
    ⟨P.rowLens, fun {i} hi ↦ P.pos_of_mem_rowLens i (by simpa using hi),
      by rw [Multiset.sum_coe, YoungDiagram.sum_rowLens_eq_card,h]⟩
  refine ⟨p,?_⟩
  apply YoungDiagram.equivListRowLens.injective
  apply Subtype.ext
  change (partitionDiagram p).rowLens = P.rowLens
  rw [partitionDiagram_rowLens]
  change (P.rowLens : Multiset ℕ).sort (· ≥ ·) = _
  rw [Multiset.coe_sort]
  exact List.mergeSort_eq_self (· ≥ ·) P.rowLens_sorted.pairwise

@[simp] theorem mem_level : P ∈ level n ↔ P.card = n := by
  simp only [level,mem_image,mem_univ,true_and]
  exact ⟨by rintro ⟨p,rfl⟩; exact partitionDiagram_card p,partition_of_card⟩

def up (P : YoungDiagram) (n : ℕ) := (level n).filter (Horizontal P)
def down (Q : YoungDiagram) (n : ℕ) := (level n).filter fun P ↦ Horizontal P Q

@[simp] theorem mem_up : Q ∈ up P n ↔ Q.card = n ∧ Horizontal P Q := by simp [up]
@[simp] theorem mem_down : P ∈ down Q n ↔ P.card = n ∧ Horizontal P Q := by simp [down]

theorem horizontal_rows : Horizontal P Q ↔
    ∀ i, Q.rowLen (i+1) ≤ P.rowLen i ∧ P.rowLen i ≤ Q.rowLen i := TypeA.strip_iff

theorem card_mono (h : Horizontal P Q) : P.card ≤ Q.card :=
  card_le_card (horizontal_cells.mp h).1

theorem horizontal_eq (h : Horizontal P Q) (he : Q.card ≤ P.card) : P = Q :=
  YoungDiagram.ext (eq_of_subset_of_card_le (horizontal_cells.mp h).1 he)

theorem horizontal_self (P : YoungDiagram) : Horizontal P P := fun _ ↦ ⟨le_rfl,by omega⟩

@[simp] theorem up_self (P : YoungDiagram) : up P P.card = {P} := by
  ext Q
  rw [mem_up,mem_singleton]
  exact ⟨fun h ↦ (horizontal_eq h.2 h.1.le).symm,by rintro rfl; exact ⟨rfl,horizontal_self _⟩⟩

theorem rows_ext (e : ∀ i, P.rowLen i = Q.rowLen i) : P = Q := by
  ext ⟨i,j⟩
  simp only [YoungDiagram.mem_cells,YoungDiagram.mem_iff_lt_rowLen,e]

theorem row_sum (h : P.colLen 0 ≤ n) : P.card = ∑ i ∈ range n, P.rowLen i := by
  simpa only [YoungDiagram.colLen_transpose,YoungDiagram.card_transpose]
    using (show P.transpose.card = _ from
      LayerCuts.card_cols P.transpose (by rwa [YoungDiagram.rowLen_transpose]))

/-- Reconstruct the diagram of a decreasing, eventually zero sequence. -/
def drawRows (f : ℕ → ℕ) (hf : Antitone f) (n : ℕ) : YoungDiagram where
  cells := ((range n) ×ˢ (range (f 0))).filter fun x ↦ x.2 < f x.1
  isLowerSet := by
    intro ⟨i,j⟩ ⟨k,l⟩ e hx
    simp only [mem_coe,mem_filter,mem_product,mem_range] at hx ⊢
    exact ⟨⟨lt_of_le_of_lt e.1 hx.1.1,lt_of_le_of_lt e.2 hx.1.2⟩,
      lt_of_le_of_lt e.2 (hx.2.trans_le (hf e.1))⟩

theorem drawRows_row {f : ℕ → ℕ} {hf : Antitone f} (hz : ∀ i, n ≤ i → f i = 0) (i : ℕ) :
    (drawRows f hf n).rowLen i = f i := by
  apply eq_of_forall_lt_iff
  intro j
  rw [← YoungDiagram.mem_iff_lt_rowLen]
  change (i,j) ∈ Finset.filter _ _ ↔ _
  simp only [mem_filter,mem_product,mem_range]
  refine and_iff_right_of_imp fun hj ↦ ⟨?_,hj.trans_le (hf (Nat.zero_le _))⟩
  by_contra! he
  rw [hz i he] at hj
  omega

end BMSZ.Counting.Pieri

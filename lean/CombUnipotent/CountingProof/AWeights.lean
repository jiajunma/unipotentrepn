import CombUnipotent.CountingProof.ASigned

/-! # The two distinguished weights of the interlacing diagram -/

namespace BMSZ.TypeA
open Orbit LayerCuts Finset

variable {μ ν : YoungDiagram} {N : ℕ}

theorem card_rows (μ : YoungDiagram) (hn : μ.colLen 0 ≤ N) :
    μ.card = ∑ i ∈ range N, μ.rowLen i := by
  have he : μ.transpose.rowLen 0 ≤ N := by rwa [YoungDiagram.rowLen_transpose]
  simpa only [← show μ.transpose.card = μ.transpose.cells.card from rfl,
    YoungDiagram.colLen_transpose,YoungDiagram.card_transpose] using card_cols μ.transpose he

/-- Zero-based index of the second row of the current pair. -/
def mate (i : ℕ) := i / 2 * 2 + 1

theorem mate_step (i : ℕ) : mate (i+2) = mate i + 2 := by unfold mate; omega

namespace AR

def core (a : AR μ) : YoungDiagram := Cuts.layer a.val a.property.2.mono 0

theorem core_col (a : AR μ) (j : ℕ) : a.core.colLen j = 2 * (a.erase.val.colLen j / 2) :=
  a.property.2.even_part j

theorem core_row (a : AR μ) (i : ℕ) : a.core.rowLen i = a.erase.val.rowLen (mate i) := by
  apply eq_of_forall_lt_iff
  intro j
  rw [← YoungDiagram.mem_iff_lt_rowLen,YoungDiagram.mem_iff_lt_colLen,
    ← YoungDiagram.mem_iff_lt_rowLen,YoungDiagram.mem_iff_lt_colLen,a.core_col]
  unfold mate
  omega

theorem dot_card (a : AR μ) : a.val.countSym .dot = a.core.card := by
  unfold PaintedYoungDiagram.countSym
  change _ = (a.val.shape.cells.filter fun c ↦ (a.val.paint c.1 c.2).layerOrd ≤ 0).card
  congr 1
  ext ⟨i,j⟩
  cases he : a.val.paint i j <;> simp [he,DRCSymbol.layerOrd]

theorem d_card (a : AR μ) : a.val.countSym .d + a.erase.val.card = μ.card := by
  have he : a.erase.val.cells =
      a.val.shape.cells.filter (fun c ↦ ¬a.val.paint c.1 c.2 = .d) := by
    change (a.val.shape.cells.filter fun c ↦ (a.val.paint c.1 c.2).layerOrd ≤ 3) = _
    ext ⟨i,j⟩
    simp only [Finset.mem_filter]
    cases a.val.paint i j <;> simp [DRCSymbol.layerOrd]
  change _ + a.erase.val.cells.card = _
  rw [he,PaintedYoungDiagram.countSym,card_filter_add_card_filter_not,a.property.1]

theorem dots_sum (a : AR μ) :
    a.val.countSym .dot = ∑ i ∈ range (μ.colLen 0), a.erase.val.rowLen (mate i) := by
  have hi : a.core.colLen 0 ≤ μ.colLen 0 := by
    rw [core_col]
    have := a.erase.property 0
    omega
  rw [dot_card,card_rows _ hi]
  simp only [core_row]

theorem d_sum (a : AR μ) :
    a.val.countSym .d =
      ∑ i ∈ range (μ.colLen 0), (μ.rowLen i - a.erase.val.rowLen i) := by
  have h := a.d_card
  rw [card_rows a.erase.val (a.erase.property 0).1,card_rows μ le_rfl] at h
  apply Nat.add_right_cancel (m := ∑ i ∈ range (μ.colLen 0), a.erase.val.rowLen i)
  rw [h,← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ (Nat.sub_add_cancel (a.erase.row i).2).symm

end AR

/-- Number of boxes through the penultimate color in a column. -/
def kept (E : SYD) (i : ℕ) := E.cols.getD i 0 - (E.value i).1

theorem kept_step (a b : Signs) (E : SYD) (i : ℕ) :
    kept (a :: b :: E) (i+2) = kept E i := by
  simp only [kept,SYD.cols,List.getD_cons_succ,SYD.value_succ,List.tail_cons]

theorem first_formula (E : SYD) :
    2 * E.sig.1 = (∑ i ∈ range E.length, kept E (mate i)) +
      2 * ∑ i ∈ range E.length, (E.value i).1 := by
  match E with
  | [] => simp [SYD.sig]
  | [a] => simp [kept,mate,SYD.sig,SYD.fc,SYD.cols,SYD.value]
  | a :: b :: E =>
    have h := first_formula E
    have he : kept (a :: b :: E) 1 = b.2 + SYD.rows E := by
      simp only [kept,SYD.cols,List.getD_cons_succ,List.getD_cons_zero,SYD.value,SYD.rows]
      omega
    rw [SYD.sig_pair]
    simp only [List.length_cons,sum_range_succ',mate_step,kept_step,
      show mate 0 = 1 from rfl,show mate (0+1) = 1 from rfl,he,
      SYD.value_succ,List.tail_cons,SYD.value_zero,SYD.hd_cons]
    omega


theorem unitary_kept (u : UA μ) (i : ℕ) :
    kept (unitaryEquiv μ u).val i = (unitaryFlip μ u).erase.val.rowLen i := by
  have ha := ((unitaryFlip μ u).erase.row i).2
  rw [YoungDiagram.rowLen_transpose] at ha
  rw [kept,(unitaryEquiv μ u).property,YoungDiagram.colLens_getD,unitary_value]
  omega

theorem unitary_first (u : UA μ) :
    2 * (unitaryEquiv μ u).val.sig.1 = u.val.countSym .dot + 2 * u.val.countSym .r := by
  have hd : u.val.countSym .dot = (unitaryFlip μ u).val.countSym .dot :=
    (count_flip u.val .dot).symm
  have hr : u.val.countSym .r = (unitaryFlip μ u).val.countSym .d :=
    (count_flip u.val .d).symm
  rw [first_formula,hd,hr,(unitaryEquiv μ u).length,AR.dots_sum,AR.d_sum]
  simp only [unitary_kept,unitary_value,YoungDiagram.rowLen_transpose]

theorem unitary_total (u : UA μ) :
    u.val.countSym .dot + u.val.countSym .s + u.val.countSym .r = μ.card := by
  have hn (x : DRCSymbol) (hc : x ≠ .dot) (hs : x ≠ .s) (hr : x ≠ .r) :
      u.val.countSym x = 0 := by
    rw [PaintedYoungDiagram.countSym,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
    intro ⟨i,j⟩ _
    rcases u.property.2.colors i j with h|h|h <;> simp [h,Ne.symm hc,Ne.symm hs,Ne.symm hr]
  have he := u.val.card_eq_sum_countSym
  rw [u.property.1,hn .c (by decide) (by decide) (by decide),
    hn .d (by decide) (by decide) (by decide),Nat.add_zero] at he
  exact he.symm

theorem unitary_signature (u : UA μ) :
    (unitaryEquiv μ u).val.sig = signature u.val := by
  have h := unitary_first u
  have he := (unitaryEquiv μ u).val.sig_total
  rw [(unitaryEquiv μ u).property,YoungDiagram.sum_colLens_eq_card] at he
  have := unitary_total u
  rw [signature,Prod.ext_iff]
  dsimp only
  omega

abbrev UnitFixed (μ : YoungDiagram) (pq : Signs) := {u : UA μ // signature u.val = pq}
abbrev SignFixed (μ : YoungDiagram) (pq : Signs) := {e : Signed μ // e.val.sig = pq}

/-- A direct combinatorial equivalence for the second equality of (7.11).
It does not require the good-parity hypothesis. -/
def unitaryFixedEquiv (μ : YoungDiagram) (pq : Signs) :
    UnitFixed μ pq ≃ SignFixed μ pq :=
  (unitaryEquiv μ).subtypeEquiv fun u ↦ by rw [unitary_signature]

theorem eq_7_11 (μ : YoungDiagram) (pq : Signs) :
    Nat.card (UnitFixed μ pq) = Nat.card (SignFixed μ pq) :=
  Nat.card_congr (unitaryFixedEquiv μ pq)

end BMSZ.TypeA

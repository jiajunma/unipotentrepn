import CombUnipotent.CountingProof.ACount

/-! # Unitary descent on the actual paintings, Construction Lemma 12.3 -/

namespace BMSZ.TypeA
open Orbit

variable {μ : YoungDiagram} {xs : DualPart} {cv : Bool} {i j : ℕ}

theorem shift_width (μ : YoungDiagram) (i : ℕ) :
    μ.shiftLeft.rowLen i = μ.rowLen i - 1 := by
  apply eq_of_forall_lt_iff
  intro j
  rw [← YoungDiagram.mem_iff_lt_rowLen,YoungDiagram.mem_shiftLeft,YoungDiagram.mem_iff_lt_rowLen]
  omega

theorem shift_cols (μ : YoungDiagram) : μ.shiftLeft.colLens = μ.colLens.tail := by
  apply List.ext_getElem
  · rw [YoungDiagram.length_colLens,List.length_tail,YoungDiagram.length_colLens,shift_width]
  intro i h k
  rw [YoungDiagram.getElem_colLens h,List.getElem_tail,YoungDiagram.getElem_colLens,
    YoungDiagram.colLen_shiftLeft]

theorem kept_tail (E : SYD) (j : ℕ) : kept E.tail j = kept E (j+1) := by
  rw [kept,kept,SYD.value_succ,← SYD.tail_cols]
  cases E.cols <;> simp

theorem UA.paint_r (u : UA μ) (i j : ℕ) : u.val.paint i j = .r ↔
    kept (unitaryEquiv μ u).val j ≤ i ∧ i < μ.colLen j := by
  let a := unitaryFlip μ u
  have ht : u.val.paint i j = .r ↔ a.val.paint j i = .d :=
    (switch_eq _ .d).symm
  rw [ht,LayerCuts.Cuts.read_d (hm := a.property.2.mono),a.read_table,
    unitary_kept,a.property.1,YoungDiagram.colLen_transpose]
  change a.erase.val.colLen i ≤ j ∧ j < μ.rowLen i ↔ a.erase.val.rowLen j ≤ i ∧ _
  have he : j < a.erase.val.colLen i ↔ i < a.erase.val.rowLen j := by
    rw [← YoungDiagram.mem_iff_lt_colLen,YoungDiagram.mem_iff_lt_rowLen]
  rw [← not_lt,he,not_lt,← YoungDiagram.mem_iff_lt_rowLen,YoungDiagram.mem_iff_lt_colLen]

theorem UA.ext_r {u v : UA μ}
    (hr : ∀ i j, (i,j) ∈ μ → (u.val.paint i j = .r ↔ v.val.paint i j = .r)) : u = v := by
  apply (unitaryFlip μ).injective
  apply AR.sign_inj
  funext i
  have he (j : ℕ) : u.val.paint i j = .r ↔ v.val.paint i j = .r := by
    by_cases h : (i,j) ∈ μ
    · exact hr i j h
    · rw [u.val.paint_outside _ _ (by rwa [u.property.1]),
        v.val.paint_outside _ _ (by rwa [v.property.1])]
  change decide (switch (u.val.paint i _) = .d) = decide (switch (v.val.paint i _) = .d)
  simp only [switch_eq,show switch .d = .r from rfl,he]

def UA.descend (u : UA μ) : UA μ.shiftLeft :=
  (unitaryEquiv μ.shiftLeft).symm
    ⟨(unitaryEquiv μ u).val.tail,by rw [← SYD.tail_cols,(unitaryEquiv μ u).property,shift_cols]⟩

theorem UA.signed_descend (u : UA μ) :
    (unitaryEquiv μ.shiftLeft u.descend).val = (unitaryEquiv μ u).val.tail := by
  rw [descend,Equiv.apply_symm_apply]

theorem UA.descend_r (u : UA μ) (i j : ℕ) :
    u.descend.val.paint i j = .r ↔ u.val.paint i (j+1) = .r := by
  rw [paint_r,paint_r,signed_descend,kept_tail,YoungDiagram.colLen_shiftLeft]

/-- The disjunction in Lemma 12.3 is part of the specification. -/
def UA.Rule (u : UA μ) (v : UA μ.shiftLeft) : Prop :=
  ∀ i j, (i,j) ∈ μ.shiftLeft →
    ((u.val.paint i (j+1) = .dot ∨ u.val.paint i (j+1) = .s) →
      v.val.paint i j = .dot ∨ v.val.paint i j = .s) ∧
    (u.val.paint i (j+1) = .r → v.val.paint i j = .r)

theorem UA.rule_iff (u : UA μ) (v : UA μ.shiftLeft) : u.Rule v ↔ v = u.descend := by
  constructor
  · intro h
    apply ext_r
    intro i j hm
    rw [descend_r]
    have hi := h i j hm
    have hu := u.property.2.colors i (j+1)
    grind
  · rintro rfl i j _
    have he := u.descend_r i j
    have hv := u.descend.property.2.colors i j
    grind

/-- The label is forced before constructing the new painting. -/
def next (cv : Bool) (xs : DualPart) : Bool := !cv && xs.sum % 2 == 1

def Good (cv : Bool) (xs : DualPart) : Prop := ∀ x ∈ xs, x%2 = required cv xs

theorem Good.step (hs : xs.SortedGE) (hg : Good cv xs) : Good (next cv xs) xs.tail := by
  cases xs with
  | nil => simp [Good]
  | cons x xs =>
    have h := hg x List.mem_cons_self
    intro k hk
    have ha := hg k (List.mem_cons_of_mem x hk)
    have hc : cv = true → (x::xs).sum%2 ≠ 1 := by
      rintro rfl ho
      exact cover_odd hs ho (fun y hy ha ↦ (ha (hg y hy)).elim)
    cases cv <;> simp only [List.tail_cons,next,required,List.sum_cons,Bool.not_true,
      Bool.not_false,Bool.false_and,Bool.true_and,Bool.toNat_false,Bool.toNat_true] at h ha hc ⊢
    · have ho : (x + xs.sum)%2 = 0 ∨ (x + xs.sum)%2 = 1 := by omega
      rcases ho with ho|ho <;> simp [ho] <;> omega
    · have := hc trivial
      omega

theorem lemma_12_3 (hg : Good cv μ.colLens) (u : UA μ) :
    Good (next cv μ.colLens) μ.shiftLeft.colLens ∧ ∃! v : UA μ.shiftLeft, u.Rule v := by
  rw [shift_cols]
  exact ⟨hg.step μ.colLens_sorted,u.descend,(u.rule_iff _).mpr rfl,fun v hv ↦ (u.rule_iff v).mp hv⟩

end BMSZ.TypeA

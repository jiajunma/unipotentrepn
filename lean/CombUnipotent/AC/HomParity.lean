import CombUnipotent.CountingProof.ATowerPaperBuild
import CombUnipotent.AC.HomPainting

/-! # The two determinant phases forced by first-column deletion -/

noncomputable section

namespace BMSZ.AC.TypeA.HomCompact

open Matrix Module
open scoped Classical
open BMSZ.TypeA

theorem target_parity (t : PUP) (ht : t.shape.colLens ≠ []) :
    t.group.1 = true ↔ t.descend.shape.card % 2 = 1 := by
  change t.cover = true ↔ t.shape.shiftLeft.card % 2 = 1
  rw [← YoungDiagram.sum_colLens_eq_card,shift_cols]
  have hg := t.good
  cases he : t.shape.colLens with
  | nil => exact (ht he).elim
  | cons x xs =>
    rw [he] at hg
    have hx := hg x List.mem_cons_self
    cases hc : t.cover <;>
      simp only [hc,required,List.sum_cons,List.tail_cons,Bool.toNat_true,
        Bool.toNat_false] at hx ⊢ <;> simp <;> omega

theorem source_parity (t : PUP) :
    t.descend.group.1 = true ↔ t.shape.card % 2 = 1 := by
  change t.descend.cover = true ↔ _
  rw [Tower.next_iff]
  refine ⟨And.right,fun ho ↦ ⟨?_,ho⟩⟩
  cases hc : t.cover with
  | false => rfl
  | true =>
    have hg := t.good
    rw [hc] at hg
    rw [← YoungDiagram.sum_colLens_eq_card] at ho
    exact (cover_odd t.shape.colLens_sorted ho (fun y hy hne ↦ (hne (hg y hy)).elim)).elim

theorem painting_parity (t : PUP) (ht : t.shape.colLens ≠ []) :
    (t.group.1 = true ↔ (t.descend.group.2.1 + t.descend.group.2.2) % 2 = 1) ∧
    (t.descend.group.1 = true ↔ (t.group.2.1 + t.group.2.2) % 2 = 1) := by
  have hd (v : PUP) : v.group.2.1 + v.group.2.2 = v.shape.card := v.dimension
  rw [hd,hd]
  exact ⟨target_parity t ht,source_parity t⟩

end BMSZ.AC.TypeA.HomCompact

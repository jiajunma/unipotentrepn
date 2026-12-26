import CombUnipotent.CountingProof.ATower

/-! # The one-row painting for U(2,1) in Construction §12.2 -/

noncomputable section

namespace BMSZ.UnitaryFock
open Module LinearMap Finset

open BMSZ.TypeA BMSZ.Orbit


theorem paint_dot {μ : YoungDiagram} (u : UA μ) (i j : ℕ) :
    ((i,j) ∈ μ ∧ u.val.paint i j = .dot) ↔
      i < kept (unitaryEquiv μ u).val (mate j) := by
  let a := unitaryFlip μ u
  rw [unitary_kept,← AR.core_row]
  change _ ↔ i < a.core.rowLen j
  rw [← YoungDiagram.mem_iff_lt_rowLen,YoungDiagram.mem_iff_lt_colLen (μ := a.core)]
  change _ ↔ j < (LayerCuts.Cuts.read a.val a.property.2.mono).z i
  rw [LayerCuts.Cuts.read_z,a.property.1,YoungDiagram.mem_transpose]
  change _ ↔ _ ∧ switch (u.val.paint i j) = .dot
  rw [switch_eq]
  rfl

def rows : DualPart := [1,1,1]
def signs : SYD := [(0,0),(0,0),(1,0)]
theorem sorted : rows.SortedGE := by decide +kernel
theorem pos : ∀ i ∈ rows, 0 < i := by simp [rows]
theorem good : Good false rows := by simp [TypeA.Good,rows,required]
def shape := diagram rows sorted

theorem columns : shape.colLens = rows := YoungDiagram.colLens_ofColLens pos

def painting : PUP :=
  ⟨shape,false,(unitaryEquiv shape).symm
    ⟨signs,by rw [columns]; decide +kernel⟩,by rw [columns]; exact good⟩

theorem signed : painting.signData = signs := by
  exact congrArg Subtype.val ((unitaryEquiv shape).apply_symm_apply
    ⟨signs,by rw [columns]; decide +kernel⟩)

theorem example_tower : painting.tower =
    [(false,(2,1)),(true,(1,1)),(false,(1,0)),(true,(0,0))] := by
  rw [PUP.tower,signed]
  change levels false signs = _
  decide +kernel

theorem count : unitaryCount false rows (2,1) = 1 := by decide +kernel

theorem groups : painting.group = (false,(2,1)) ∧
    painting.descend.group = (true,(1,1)) ∧
    painting.descend.descend.group = (false,(1,0)) := by
  have ht := example_tower
  have he : painting.shape.colLens = [1,1,1] := columns
  have hn (t : PUP) : t.descend.shape.colLens = t.shape.colLens.tail :=
    shift_cols t.shape
  rw [PUP.tower_step painting (by simp [he]),PUP.tower_step painting.descend
    (by simp [hn,he]),PUP.tower_step painting.descend.descend (by simp [hn,he])] at ht
  simp only [List.cons.injEq] at ht
  exact ⟨ht.1,ht.2.1,ht.2.2.1⟩

theorem example_paint :
    painting.u.val.paint 0 0 = .dot ∧ painting.u.val.paint 0 1 = .dot ∧
    painting.u.val.paint 0 2 = .r := by
  have he : (unitaryEquiv painting.shape painting.u).val = signs := signed
  have hh : painting.shape.colLen 2 = 1 := by
    rw [← YoungDiagram.colLens_getD,show painting.shape.colLens = rows from columns]
    rfl
  refine ⟨((paint_dot _ _ _).mpr ?_).2,((paint_dot _ _ _).mpr ?_).2,
    (UA.paint_r _ _ _).mpr ?_⟩ <;> rw [he] <;> try rw [hh]
  all_goals decide +kernel

theorem example_lower_paint :
    painting.descend.u.val.paint 0 0 = .s ∧
    painting.descend.u.val.paint 0 1 = .r ∧
    painting.descend.descend.u.val.paint 0 0 = .r := by
  have hr : painting.descend.u.val.paint 0 1 = .r :=
    (painting.u.descend_r 0 1).mpr example_paint.2.2
  refine ⟨?_,hr,(painting.descend.u.descend_r 0 0).mpr hr⟩
  have he : (unitaryEquiv painting.descend.shape painting.descend.u).val = signs.tail :=
    painting.descend_eq.trans (congrArg List.tail signed)
  rcases painting.descend.u.property.2.colors 0 0 with h|h|h
  · have hm : (0,0) ∈ painting.descend.shape := by
      rw [YoungDiagram.mem_iff_lt_colLen,← YoungDiagram.colLens_getD,
        show painting.descend.shape.colLens = rows.tail from
          (shift_cols painting.shape).trans (congrArg List.tail columns)]
      decide +kernel
    have := (paint_dot _ _ _).mp ⟨hm,h⟩
    rw [he] at this
    exact absurd this (by decide +kernel)
  · exact h
  · have := ((UA.paint_r _ _ _).mp h).1
    rw [he] at this
    exact absurd this (by decide +kernel)

theorem singleton :
    Nat.card (UnitFixed shape (2,1)) = 1 :=
  (thm_12_5_indices sorted pos good (2,1)).2.trans count

end BMSZ.UnitaryFock

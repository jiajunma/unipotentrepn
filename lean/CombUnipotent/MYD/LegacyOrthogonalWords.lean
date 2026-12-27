import CombUnipotent.MYD.LegacySelectionCM
import CombUnipotent.MYD.LegacySelectionB
import CombUnipotent.MYD.LegacySelectionD

/-!
# Corrections on tuples of words in standalone.descent

Each update reads the original columns and changes letters of the naive
answer without modifying its shape. The finite representation also makes
the guards for a missing column and a missing letter explicit.
-/

noncomputable section
namespace BMSZ.Construction.LegacySelection
open DualPart DualPart.Counting
open BMSZ.Counting.LegacyFill BMSZ.Counting.LegacyTwist
open scoped Classical

abbrev Patch := ℕ → ℕ → DRCSymbol → DRCSymbol

def edit (f : Patch) (ds : List Word) : List Word :=
  ds.mapIdx fun j a ↦ a.mapIdx fun i x ↦ f i j x

def changed (f : Patch) (D : PaintedYoungDiagram) : PaintedYoungDiagram :=
  .onShape D.shape (fun i j ↦ f i j (D.paint i j))

theorem edit_tuple (f : Patch) (D : PaintedYoungDiagram) :
    edit f (tuple D) = tuple (changed f D) := by
  apply List.ext_getElem
  · simp [edit,tuple,changed,PaintedYoungDiagram.onShape]
  intro j hj hj'
  simp only [edit,tuple,List.getElem_mapIdx,List.getElem_map,List.getElem_range]
  apply List.ext_getElem
  · simp [changed,PaintedYoungDiagram.onShape]
  intro i hi hi'
  have hm : (i,j) ∈ D.shape := YoungDiagram.mem_iff_lt_colLen.mpr (by simpa using hi)
  rw [List.getElem_mapIdx,column_get,column_get]
  simp [changed,PaintedYoungDiagram.onShape,hm]

theorem edit_iff (f : Patch) {D E : PaintedYoungDiagram} (hs : D.shape = E.shape) :
    edit f (tuple D) = tuple E ↔
      ∀ i j, (i,j) ∈ E.shape → f i j (D.paint i j) = E.paint i j := by
  rw [edit_tuple,tuple_injective.eq_iff]
  constructor
  · intro he i j hm
    have ht := congrArg (fun T : PaintedYoungDiagram ↦ T.paint i j) he
    simpa [changed,PaintedYoungDiagram.onShape,hs,hm] using ht
  · intro he
    refine PaintedYoungDiagram.ext' hs ?_
    funext i j
    by_cases hm : (i,j) ∈ E.shape
    · simpa [changed,PaintedYoungDiagram.onShape,hs,hm] using he i j hm
    · simp [changed,PaintedYoungDiagram.onShape,hs,hm,E.paint_outside i j hm]

/-- Reading past the end of a word fails the r-or-d test. -/
def isRD (a : Word) (i : ℕ) : Prop :=
  a.getD i .dot = .r ∨ a.getD i .dot = .d

def patchLB (g : RootType) (s : Bool) (t : Tuples) : Patch := fun i j x ↦
  let m := (t.1.getD 0 []).length
  if g = .Bplus ∧ s = false ∧ 2 ≤ t.1.length + t.2.length ∧ 0 < m ∧
      isRD (t.2.getD 0 []) (m-1) ∧ i = m-1 ∧ j = 0 then .s else x

def patchRB (g : RootType) (s : Bool) (t : Tuples) : Patch := fun i j x ↦
  let m := (t.1.getD 0 []).length
  let n := (t.2.getD 1 []).length
  if g = .Bplus ∧ 0 < n ∧ isRD (t.2.getD 0 []) (n-1) ∧ i = n-1 ∧ j = 0 ∧
      (s = true ∨ m < n ∧ x = .d) then .r else x

def patchD (s : Bool) (t : Tuples) : Patch := fun i j x ↦
  let a := t.1.getD 0 []
  let b := t.1.getD 1 []
  let m := b.length
  if j ≠ 0 then x
  else if s = false ∧ (m = (t.2.getD 0 []).length + 1 ∧ m > 0) ∧
      b.getD (m-1) .dot = .c ∧ ∀ k, m-1 ≤ k → k < a.length → isRD a k then
    if i = m-1 then .r else x
  else if s = true ∧ m ≥ 2 ∧ (a.getD (m-2) .dot = .r ∨ a.getD (m-2) .dot = .c) then
    if i = m-2 then .r else if i = m-1 then a.getD (m-2) .dot else x
  else x

/-- Applying the edits to the two finite lists after naive descent. -/
def runB (g : RootType) (s : Bool) (a : Tuples) : Tuples × RootType :=
  let z := runNaive g a
  ((edit (patchLB g s a) z.1.1,edit (patchRB g s a) z.1.2),z.2)

def runD (s : Bool) (a : Tuples) : Tuples × RootType :=
  let z := runNaive .D a
  ((edit (patchD s a) z.1.1,z.1.2),z.2)

variable {τ : PBP} (w : PPSet) (k i j : ℕ)

theorem two_columns (hc : τ.correctB) :
    2 ≤ (tuple τ.P).length + (tuple τ.Q).length := by
  obtain ⟨hm,hq⟩ := hc
  have hp : (0,0) ∈ τ.P.shape := YoungDiagram.mem_iff_lt_colLen.mpr hm
  have ht : (τ.P.shape.colLen 0 - 1,0) ∈ τ.Q.shape := by
    by_contra hn
    have he := τ.Q.paint_outside _ _ hn
    simp [he] at hq
  have hu : (0,0) ∈ τ.Q.shape :=
    τ.Q.shape.isLowerSet (Prod.mk_le_mk.mpr ⟨by simp,le_rfl⟩) ht
  rw [YoungDiagram.mem_iff_lt_rowLen] at hp hu
  simp only [tuple,List.length_map,List.length_range]
  omega

theorem patchLB_eq (hb : PBP.IsB τ.γ) :
    patchLB τ.γ (decide (k ∈ w)) (packed τ) i j (τ.naive.P.paint i j) = leftB τ w k i j := by
  have ht : (2 ≤ (tuple τ.P).length + (tuple τ.Q).length ∧
      0 < τ.P.shape.colLen 0 ∧ isRD ((tuple τ.Q).getD 0 []) (τ.P.shape.colLen 0-1)) ↔
      τ.correctB := by
    simp only [isRD,tuple_paint]
    exact ⟨And.right,fun hc ↦ ⟨two_columns hc,hc⟩⟩
  simp only [patchLB,packed_tuple,tuple_height,decide_eq_false_iff_not,leftB,(τ.naive_B hb i j).1]
  split_ifs <;> grind

theorem patchRB_eq (hb : PBP.IsB τ.γ) :
    patchRB τ.γ (decide (k ∈ w)) (packed τ) i j (τ.naive.Q.paint i j) = rightB τ w k i j := by
  simp only [patchRB,packed_tuple,tuple_height,isRD,tuple_paint,decide_eq_true_eq,rightB,
    PBP.rightTest,(τ.naive_B hb i j).2]
  split_ifs <;> grind

theorem patchD_eq (hd : τ.γ = .D) :
    patchD (decide (k ∈ w)) (packed τ) i j (τ.naive.P.paint i j) = leftD τ w k i j := by
  simp only [patchD,packed_tuple,tuple_height,isRD,tuple_paint,decide_eq_true_eq,
    decide_eq_false_iff_not,leftD,PBP.r2_eq_r3_D,(τ.naive_D hd i j).1]
  split_ifs <;> grind

end BMSZ.Construction.LegacySelection

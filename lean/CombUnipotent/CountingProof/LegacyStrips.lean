import CombUnipotent.CountingProof.LegacyDigits
import CombUnipotent.CountingProof.LegacyFill

/-!
# Successive deletion steps in the original painting generator

The two digit orders use different conventions. In a block of equal
height the digit counts columns *kept*. For the row deletion a digit
counts cells *removed*. A missing block has bound zero, so retaining
it changes no choice.
-/

namespace BMSZ.Counting.LegacyFill
open TypeA LegacyDigits Pieri

variable {P Q : YoungDiagram}

def bounds (P : YoungDiagram) : List ℕ :=
  List.ofFn fun i : Fin (P.colLen 0) ↦ multiplicity P i

@[simp] theorem bounds_length (P : YoungDiagram) : (bounds P).length = P.colLen 0 := by
  simp [bounds]

abbrev Admissible (P : YoungDiagram) :=
  {l : List ℕ // List.Forall₂ (· ≤ ·) l (bounds P)}

theorem coordinate (t : Admissible P) (i : Fin (P.colLen 0)) :
    t.val[i.val]?.getD 0 ≤ multiplicity P i.val := by
  have h : i.val < (bounds P).length := by simp
  have hi : i.val < t.val.length := by rw [t.prop.length_eq]; exact h
  have hn := t.prop.get hi h
  simpa [List.getElem?_eq_getElem hi,bounds] using hn

def coordinates (P : YoungDiagram) : Admissible P ≃ CutsA P where
  toFun t i := ⟨t.val[i.val]?.getD 0,Nat.lt_succ_of_le (coordinate t i)⟩
  invFun t := ⟨List.ofFn fun i ↦ (t i).val, by
    rw [List.forall₂_iff_get]
    refine ⟨by simp, ?_⟩
    intro i h g
    have hi : i < P.colLen 0 := by simpa using g
    simpa [bounds] using Nat.le_of_lt_succ (t ⟨i,hi⟩).isLt⟩
  left_inv t := by
    apply Subtype.ext
    apply List.ext_getElem
    · simpa using t.prop.length_eq.symm
    · intro i h g
      simp [List.getElem?_eq_getElem g]
  right_inv t := by
    funext i
    apply Fin.ext
    simp

def horizontalDigits (P : YoungDiagram) :
    {l : List ℕ // l ∈ cDigits (bounds P).reverse} ≃ Admissible P where
  toFun t := ⟨t.val.reverse, by
    have h := List.forall₂_reverse_iff.mpr (mem_cDigits.mp t.prop)
    simpa using h⟩
  invFun t := ⟨t.val.reverse,mem_cDigits.mpr (List.forall₂_reverse_iff.mpr t.prop)⟩
  left_inv _ := Subtype.ext (List.reverse_reverse _)
  right_inv _ := Subtype.ext (List.reverse_reverse _)

def reverseSizes (P : YoungDiagram) : Equiv.Perm (CutsA P) where
  toFun t i := (t i).rev
  invFun t i := (t i).rev
  left_inv t := funext fun i ↦ Fin.rev_involutive (t i)
  right_inv t := funext fun i ↦ Fin.rev_involutive (t i)

def verticalDigits (P : YoungDiagram) :
    {l : List ℕ // l ∈ rDigits (bounds P)} ≃ Admissible P where
  toFun t := ⟨t.val,mem_rDigits.mp t.prop⟩
  invFun t := ⟨t.val,mem_rDigits.mpr t.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl

def transposeStrip (P : YoungDiagram) :
    Strip P.transpose ≃ {T // Vertical T P} where
  toFun t := ⟨t.val.transpose,by
    simpa [Vertical] using t.prop⟩
  invFun t := ⟨t.val.transpose,by simpa [Vertical] using t.prop⟩
  left_inv _ := Subtype.ext (YoungDiagram.transpose_transpose _)
  right_inv _ := Subtype.ext (YoungDiagram.transpose_transpose _)

def cStep (P : YoungDiagram) :
    {l : List ℕ // l ∈ cDigits (bounds P).reverse} ≃ {T // Horizontal T P} :=
  (horizontalDigits P).trans <| (coordinates P).trans <|
    (reverseSizes P).trans (stripEquiv P).symm

def rStep (P : YoungDiagram) :
    {l : List ℕ // l ∈ rDigits (bounds P.transpose)} ≃ {T // Vertical T P} :=
  (verticalDigits P.transpose).trans <| (coordinates P.transpose).trans <|
    (stripEquiv P.transpose).symm.trans (transposeStrip P)

/-- Retain the first m columns in every block of equal height. -/
theorem cStep_rows (t : {l : List ℕ // l ∈ cDigits (bounds P).reverse})
    (i : Fin (P.colLen 0)) :
    (cStep P t).val.rowLen i = P.rowLen (i.val+1) + t.val.reverse[i.val]?.getD 0 := by
  change ((reverseSizes P ((coordinates P) (horizontalDigits P t))).shape.rowLen i) = _
  rw [CutsA.shape_row,CutsA.keep,dite_eq_left i.isLt]
  change P.rowLen i.val - ((coordinates P (horizontalDigits P t)) i).rev.val = _
  rw [Fin.val_rev]
  have he : ((coordinates P (horizontalDigits P t)) i).val = t.val.reverse[i.val]?.getD 0 := rfl
  have hb := ((coordinates P (horizontalDigits P t)) i).isLt
  have hi := P.rowLen_anti i (i.val+1) (Nat.le_succ _)
  unfold TypeA.multiplicity at *
  omega

/-- The row-deletion digit is the exact number removed from this column. -/
theorem rStep_cols (t : {l : List ℕ // l ∈ rDigits (bounds P.transpose)}) (j : ℕ) :
    (rStep P t).val.colLen j = P.colLen j - t.val[j]?.getD 0 := by
  change ((coordinates P.transpose (verticalDigits P.transpose t)).shape.transpose.colLen j) = _
  rw [YoungDiagram.colLen_transpose,CutsA.shape_row,CutsA.keep]
  split
  · rw [YoungDiagram.rowLen_transpose]; rfl
  · next h =>
    have he : P.colLen j = 0 := by
      simpa using row_zero (μ := P.transpose) (le_of_not_gt h)
    rw [he,Nat.zero_sub]

private theorem contents {α β : Type*} (l : List α) {f : β → Prop}
    (e : {x // x ∈ l} ≃ {y // f y}) (b : β) :
    b ∈ (l.attach.map fun u ↦ (e u).val) ↔ f b := by
  constructor
  · intro h
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
    exact (e u).property
  · intro h
    exact List.mem_map.mpr
      ⟨e.symm ⟨b,h⟩,List.mem_attach _ _,congrArg Subtype.val (e.apply_symm_apply _)⟩

private theorem no_dupes {α β : Type*} {l : List α} (hl : l.Nodup) {f : β → Prop}
    (e : {x // x ∈ l} ≃ {y // f y}) :
    (l.attach.map fun u ↦ (e u).val).Nodup :=
  hl.attach.map (fun _ _ h ↦ e.injective (Subtype.ext h))

def fillC (P : YoungDiagram) :=
  (cDigits (bounds P).reverse).attach.map fun t ↦ (cStep P t).val

def fillR (P : YoungDiagram) :=
  (rDigits (bounds P.transpose)).attach.map fun t ↦ (rStep P t).val

@[simp] theorem mem_fillC : Q ∈ fillC P ↔ Horizontal Q P :=
  contents _ (cStep P) Q

@[simp] theorem mem_fillR : Q ∈ fillR P ↔ Vertical Q P :=
  contents _ (rStep P) Q

theorem nodup_fillC (P : YoungDiagram) : (fillC P).Nodup :=
  no_dupes (nodup_cDigits _) (cStep P)

theorem nodup_fillR (P : YoungDiagram) : (fillR P).Nodup :=
  no_dupes (nodup_rDigits _) (rStep P)

end BMSZ.Counting.LegacyFill

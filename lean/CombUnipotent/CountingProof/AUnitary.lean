import CombUnipotent.CountingProof.AGeneralLinear
import CombUnipotent.CountingProof.LayerWeight

/-! # Actual unitary paintings, Counting Definition 2.13 -/

namespace BMSZ.TypeA
open PBP.Redistribute

variable {μ : YoungDiagram} {D : PaintedYoungDiagram}

def rowCount (D : PaintedYoungDiagram) (x : DRCSymbol) (i : ℕ) : ℕ :=
  (D.shape.cells.filter fun a ↦ a.1 = i ∧ D.paint a.1 a.2 = x).card

structure UnitaryOK (D : PaintedYoungDiagram) : Prop where
  mono : D.layerMonotone
  colors : ∀ i j, D.paint i j = .dot ∨ D.paint i j = .s ∨ D.paint i j = .r
  s : NoRepeat D .s
  r : NoRepeat D .r
  even : ∀ i, rowCount D .dot i % 2 = 0

abbrev UA (μ : YoungDiagram) := {D : PaintedYoungDiagram // D.shape = μ ∧ UnitaryOK D}

def switch : DRCSymbol → DRCSymbol
  | .dot => .dot
  | .s => .c
  | .r => .d
  | .c => .s
  | .d => .r

@[simp] theorem switch_twice (x : DRCSymbol) : switch (switch x) = x := by cases x <;> rfl

theorem switch_eq (x y : DRCSymbol) : switch x = y ↔ x = switch y := by
  cases x <;> cases y <;> decide

def flip (D : PaintedYoungDiagram) : PaintedYoungDiagram where
  shape := D.shape.transpose
  paint i j := switch (D.paint j i)
  paint_outside i j h := by
    rw [D.paint_outside _ _ (fun he ↦ h (YoungDiagram.mem_transpose.mpr he))]
    rfl

@[simp] theorem flip_twice (D : PaintedYoungDiagram) : flip (flip D) = D := by
  apply PaintedYoungDiagram.ext' D.shape.transpose_transpose
  funext i j
  exact switch_twice _

theorem exchange_card (μ : YoungDiagram) (p : ℕ → ℕ → Prop) [DecidableRel p] :
    (μ.transpose.cells.filter fun a ↦ p a.2 a.1).card =
      (μ.cells.filter fun a ↦ p a.1 a.2).card := by
  apply Finset.card_bij (fun a _ ↦ a.swap)
  · rintro ⟨i,j⟩
    simp [YoungDiagram.mem_transpose]
  · intro a _ b _ h
    exact Prod.swap_injective h
  · rintro ⟨i,j⟩ h
    exact ⟨(j,i),by simpa [YoungDiagram.mem_transpose] using h,rfl⟩

theorem count_flip (D : PaintedYoungDiagram) (x : DRCSymbol) :
    (flip D).countSym x = D.countSym (switch x) := by
  simp only [PaintedYoungDiagram.countSym,flip,switch_eq]
  exact exchange_card _ (fun i j ↦ D.paint i j = switch x)

theorem col_flip (D : PaintedYoungDiagram) (i : ℕ) :
    colCount (flip D) .dot i = rowCount D .dot i := by
  simp only [colCount,rowCount,flip,switch_eq,show switch .dot = .dot by rfl]
  exact exchange_card _ (fun j k ↦ j = i ∧ D.paint j k = .dot)

theorem row_flip (D : PaintedYoungDiagram) (j : ℕ) :
    rowCount (flip D) .dot j = colCount D .dot j := by
  rw [← col_flip,flip_twice]

private theorem switch_U (x y : DRCSymbol)
    (hx : x = .dot ∨ x = .s ∨ x = .r) (hy : y = .dot ∨ y = .s ∨ y = .r)
    (h : x.layerOrd ≤ y.layerOrd) : (switch x).layerOrd ≤ (switch y).layerOrd := by
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> revert h <;> decide

private theorem switch_L (x y : DRCSymbol)
    (hx : x = .dot ∨ x = .c ∨ x = .d) (hy : y = .dot ∨ y = .c ∨ y = .d)
    (h : x.layerOrd ≤ y.layerOrd) : (switch x).layerOrd ≤ (switch y).layerOrd := by
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> revert h <;> decide

theorem UnitaryOK.flip (h : UnitaryOK D) : LinearOK (TypeA.flip D) where
  mono := fun i j k l hi hj hm ↦ switch_U _ _ (h.colors j i) (h.colors l k)
    (h.mono j i l k hj hi (YoungDiagram.mem_transpose.mp hm))
  colors i j := by
    rcases h.colors j i with e|e|e <;> simp [TypeA.flip,e,switch]
  c := fun j i k a b ↦ h.s j i k ((switch_eq _ _).mp a) ((switch_eq _ _).mp b)
  d := fun j i k a b ↦ h.r j i k ((switch_eq _ _).mp a) ((switch_eq _ _).mp b)
  even := fun i ↦ by rw [col_flip]; exact h.even i

theorem LinearOK.flip (h : LinearOK D) : UnitaryOK (TypeA.flip D) where
  mono := fun i j k l hi hj hm ↦ switch_L _ _ (h.colors j i) (h.colors l k)
    (h.mono j i l k hj hi (YoungDiagram.mem_transpose.mp hm))
  colors i j := by
    rcases h.colors j i with e|e|e <;> simp [TypeA.flip,e,switch]
  s := fun j i k a b ↦ h.c j i k ((switch_eq _ _).mp a) ((switch_eq _ _).mp b)
  r := fun j i k a b ↦ h.d j i k ((switch_eq _ _).mp a) ((switch_eq _ _).mp b)
  even := fun i ↦ by rw [row_flip]; exact h.even i

def unitaryFlip (μ : YoungDiagram) : UA μ ≃ AR μ.transpose where
  toFun u := ⟨flip u.val,congrArg YoungDiagram.transpose u.property.1,u.property.2.flip⟩
  invFun a := ⟨flip a.val,(congrArg YoungDiagram.transpose a.property.1).trans
    μ.transpose_transpose,a.property.2.flip⟩
  left_inv _ := Subtype.ext (flip_twice _)
  right_inv _ := Subtype.ext (flip_twice _)

instance (μ : YoungDiagram) : Finite (UA μ) := Finite.of_equiv _ (unitaryFlip μ).symm

/-- Equation (2.5), computed by counting actual painted boxes. -/
def signature (D : PaintedYoungDiagram) : ℕ × ℕ :=
  (D.countSym .dot / 2 + D.countSym .r,D.countSym .dot / 2 + D.countSym .s)

theorem signature_first (u : UA μ) :
    (signature u.val).1 = (unitaryFlip μ u).val.countSym .dot / 2 +
      (unitaryFlip μ u).val.countSym .d := by
  change _ = (flip u.val).countSym .dot / 2 + (flip u.val).countSym .d
  rw [count_flip,count_flip]
  rfl

end BMSZ.TypeA

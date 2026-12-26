import CombUnipotent.Specht.StageMultiplicity

/-! # Separating row and column stages while retaining the Cartan parameters -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open Source Pieri
variable {P Q : YoungDiagram} {C R : Layout}

def symbols (C R : Layout) (side : Bool) : DRCSymbol → Prop
  | .dot => True
  | .s => C.allows side false
  | .r => C.allows side true
  | .c => R.allows side false
  | .d => R.allows side true

abbrev Tables (C R : Layout) (P Q : YoungDiagram) :=
  Path P Q (symbols C R false) (symbols C R true)

abbrev Sizes (C R : Layout) := ℕ × C.Size × R.Size

def inducing (C R : Layout) (k : Sizes C R) :=
  R.attach (C.attach (paired k.1) true k.2.1) false k.2.2

def rowsOf (w : Tables C R P Q) : Stage false R P Q where
  left := ⟨w.left.r,w.left.c,w.left.addC,w.left.addD,w.leftOK.2.2.1,w.leftOK.2.2.2⟩
  right := ⟨w.right.r,w.right.c,w.right.addC,w.right.addD,w.rightOK.2.2.1,w.rightOK.2.2.2⟩

def colsOf (w : Tables C R P Q) : Stage true C w.left.r w.right.r where
  left := ⟨w.left.dot,w.left.s,w.left.addS,w.left.addR,w.leftOK.1,w.leftOK.2.1⟩
  right := ⟨w.right.dot,w.right.s,w.right.addS,w.right.addR,w.rightOK.1,w.rightOK.2.1⟩

def sizes (w : Tables C R P Q) : Sizes C R :=
  (w.left.dot.card,(colsOf w).size,(rowsOf w).size)

def combine (r : Stage false R P Q) (c : Stage true C r.left.start r.right.start)
    (h : c.left.start = c.right.start) : Tables C R P Q where
  left := ⟨c.left.start,c.left.mid,r.left.start,r.left.mid,
    c.left.one,c.left.two,r.left.one,r.left.two⟩
  right := ⟨c.right.start,c.right.mid,r.right.start,r.right.mid,
    c.right.one,c.right.two,r.right.one,r.right.two⟩
  base := h
  leftOK := ⟨c.left.skipOne,c.left.skipTwo,r.left.skipOne,r.left.skipTwo⟩
  rightOK := ⟨c.right.skipOne,c.right.skipTwo,r.right.skipOne,r.right.skipTwo⟩

abbrev Grouped (k : Sizes C R) (P Q : YoungDiagram) :=
  Σ r : Slice false R k.2.2 P Q,
    Σ c : Slice true C k.2.1 r.val.left.start r.val.right.start,
      PLift (c.val.left.start = c.val.right.start ∧ c.val.left.start.card = k.1)

def assemble (k : Sizes C R) (P Q : YoungDiagram) :
    Grouped k P Q ≃ {w : Tables C R P Q // sizes w = k} where
  toFun x := ⟨combine x.1.val x.2.1.val x.2.2.down.1,
    Prod.ext x.2.2.down.2 (Prod.ext x.2.1.prop x.1.prop)⟩
  invFun w := ⟨⟨rowsOf w.val,congrArg (fun t ↦ t.2.2) w.prop⟩,
    ⟨colsOf w.val,congrArg (fun t ↦ t.2.1) w.prop⟩,
    ⟨w.val.base,congrArg Prod.fst w.prop⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

def baseIndex (t : ℕ) (P Q : YoungDiagram) :
    Fin ((paired t).mult P Q) ≃ PLift (P = Q ∧ P.card = t) := by
  rw [mult_paired]
  split
  next h =>
    exact ⟨fun _ ↦ ⟨h⟩,fun _ ↦ 0,fun _ ↦ Subsingleton.elim _ _,fun _ ↦ rfl⟩
  next h =>
    exact ⟨Fin.elim0,fun x ↦ False.elim (h x.down),fun x ↦ Fin.elim0 x,
      fun x ↦ False.elim (h x.down)⟩

def cartanEquiv (k : Sizes C R) (P Q : YoungDiagram) :
    Fin ((inducing C R k).mult P Q) ≃ {w : Tables C R P Q // sizes w = k} := by
  refine (stageEquiv false P Q (C.attach (paired k.1) true k.2.1) R k.2.2).trans
    (Equiv.trans ?_ (assemble k P Q))
  refine Equiv.sigmaCongrRight fun r ↦ ?_
  refine (stageEquiv true _ _ (paired k.1) C k.2.1).trans ?_
  exact Equiv.sigmaCongrRight (fun _ ↦ baseIndex _ _ _)

abbrev Indices (C R : Layout) (P Q : YoungDiagram) :=
  Σ k : Sizes C R, Fin ((inducing C R k).mult P Q)

def termsEquiv (C R : Layout) (P Q : YoungDiagram) :
    Indices C R P Q ≃ Tables C R P Q :=
  (Equiv.sigmaCongrRight (fun k ↦ cartanEquiv k P Q)).trans (Equiv.sigmaFiberEquiv sizes)

theorem terms_sizes (x : Indices C R P Q) :
    sizes (termsEquiv C R P Q x) = x.1 := (cartanEquiv x.1 P Q x.2).prop

end BMSZ.Counting.Wreath

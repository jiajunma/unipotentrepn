import CombUnipotent.CountingProof.QuaternionicPaperInput
import CombUnipotent.MYD.NaiveUnique

/-! # Lemma 3.7 in the literal quaternionic cell model

The middle diagram is the right dot-s subdiagram. It is shifted one
column in C* and unchanged in D*. This works on arbitrary shapes.
-/

namespace BMSZ.Counting.Pieri.Paper
open PBP.Redistribute LayerCuts.Cuts
variable {P Q T U : YoungDiagram} {s r : Bool}

def midC (P Q : YoungDiagram) : PaperC P Q ≃ MiddleC P Q :=
  (paths _ _ (f := onlySR false false) (g := onlySR true true) trivial trivial).trans
    (middleEquivC _ _)

def midD (P Q : YoungDiagram) : PaperD P Q ≃ MiddleD P Q :=
  (paths _ _ (f := onlySR true false) (g := onlySR false true) trivial trivial).trans
    (middleEquivD _ _)

theorem erase_left {g : DRCSymbol → Prop} (a : Paper P Q (onlySR s false) g) (i j : ℕ) :
    eraseS (a.left.paint i j) = .dot := by
  by_cases hi : (i,j) ∈ a.left.shape
  · have h := a.lettersL _ _ hi
    cases he : a.left.paint i j <;> simp [he,onlySR,eraseS] at h ⊢
  · rw [a.left.paint_outside i j hi]; rfl

/-- The right r strip, including the outside-dot convention. -/
def strip (T Q : YoungDiagram) (i j : ℕ) : DRCSymbol :=
  if i < T.colLen j then .dot else if i < Q.colLen j then .r else .dot

theorem erase_right {f : DRCSymbol → Prop} (a : Paper P Q f (onlySR r true)) (i j : ℕ) :
    eraseS (a.right.paint i j) = strip a.toPath.right.s Q i j := by
  have ht : a.toPath.right.s.colLen = (read a.right a.validR.mono).t :=
    congrArg LayerCuts.Cuts.t a.read_right
  have hw : i < Q.colLen j ↔ (i,j) ∈ a.right.shape := by
    rw [a.shapeR,YoungDiagram.mem_iff_lt_colLen]
  simp only [strip,ht,read_t,hw]
  by_cases hi : (i,j) ∈ a.right.shape
  · have h := a.lettersR _ _ hi
    cases he : a.right.paint i j <;> simp [he,onlySR,eraseS,hi,DRCSymbol.layerOrd] at h ⊢
  · simp [hi,a.right.paint_outside i j hi,eraseS]

theorem erase_C (a : PaperC P Q) (i j : ℕ) :
    eraseS (a.right.paint i j) = strip (midC P Q a).val Q i j :=
  erase_right a i j

theorem erase_D (a : PaperD P Q) (i j : ℕ) :
    eraseS (a.right.paint i j) = strip (midD P Q a).val Q i j := by
  have he : a.toPath.right.s = a.toPath.left.dot :=
    (a.toPath.rightOK.1 (by simp [onlySR])).trans a.toPath.base.symm
  rw [erase_right,he]
  rfl

theorem strip_iff (ht : Vertical T Q) (hu : Vertical U Q) :
    (∀ i j, strip T Q i j = strip U Q i j) ↔ T = U := by
  refine ⟨fun h ↦ Chain.col_inj (funext fun j ↦ ?_),fun he _ _ ↦ by rw [he]⟩
  rcases lt_trichotomy (T.colLen j) (U.colLen j) with hl|he|hl
  · have hm := hl.trans_le (vertical_iff.mp hu _).2
    have := h (T.colLen j) j
    simp [strip,hl,hm] at this
  · exact he
  · have hm := hl.trans_le (vertical_iff.mp ht _).2
    have := h (U.colLen j) j
    simp [strip,hl,hm] at this

theorem reverse_vertical (h : Vertical P Q) : Vertical Q.shiftLeft P := by
  rw [vertical_iff] at h ⊢
  exact fun j ↦ by rw [YoungDiagram.colLen_shiftLeft]; exact ⟨(h _).2,(h _).1⟩

theorem shift_vertical (h : Vertical P Q) : Vertical P.shiftLeft Q.shiftLeft :=
  reverse_vertical (reverse_vertical h)

/-- The original two clauses for shifting the first right column. -/
def stepC (a : PaperC P Q) (b : PaperD P Q.shiftLeft) : Prop :=
  (∀ i j, eraseS (b.left.paint i j) = eraseS (a.left.paint i j)) ∧
  (∀ i j, eraseS (b.right.paint i j) = eraseS (a.right.paint i (j+1)))

/-- The original two clauses for shifting the first left column. -/
def stepD (a : PaperD P Q) (b : PaperC P.shiftLeft Q) : Prop :=
  (∀ i j, eraseS (b.left.paint i j) = eraseS (a.left.paint i (j+1))) ∧
  (∀ i j, eraseS (b.right.paint i j) = eraseS (a.right.paint i j))

theorem stepC_iff (a : PaperC P Q) (b : PaperD P Q.shiftLeft) :
    stepC a b ↔ (midD _ _ b).val = (midC _ _ a).val.shiftLeft := by
  have hs (T Q : YoungDiagram) (i j : ℕ) :
      strip T Q i (j+1) = strip T.shiftLeft Q.shiftLeft i j := by
    simp only [strip,YoungDiagram.colLen_shiftLeft]
  simp only [stepC,erase_left,erase_C,erase_D,hs,forall_const,true_and]
  exact strip_iff (midD _ _ b).prop.2 (shift_vertical (midC _ _ a).prop.2)

theorem stepD_iff (a : PaperD P Q) (b : PaperC P.shiftLeft Q) :
    stepD a b ↔ (midC _ _ b).val = (midD _ _ a).val := by
  simp only [stepD,erase_left,erase_C,erase_D,forall_const,true_and]
  exact strip_iff (midC _ _ b).prop.2 (midD _ _ a).prop.2

/-- Counting 10.4 and Construction 3.7(a), also when Q is empty. -/
theorem lemma_3_7_C (a : PaperC P Q) : ∃! b, stepC a b := by
  let t := midC _ _ a
  let u : MiddleD P Q.shiftLeft :=
    ⟨t.val.shiftLeft,reverse_vertical t.prop.1,shift_vertical t.prop.2⟩
  refine ⟨(midD _ _).symm u,(stepC_iff _ _).mpr ?_,fun b hb ↦ ?_⟩
  · rw [Equiv.apply_symm_apply]
  · apply (midD _ _).injective
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext ((stepC_iff a b).mp hb)

/-- Counting 10.5 and Construction 3.7(b), also when P is empty. -/
theorem lemma_3_7_D (a : PaperD P Q) : ∃! b, stepD a b := by
  let t := midD _ _ a
  let u : MiddleC P.shiftLeft Q := ⟨t.val,reverse_vertical t.prop.1,t.prop.2⟩
  refine ⟨(midC _ _).symm u,(stepD_iff _ _).mpr ?_,fun b hb ↦ ?_⟩
  · rw [Equiv.apply_symm_apply]
  · apply (midC _ _).injective
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext ((stepD_iff a b).mp hb)

variable {n : ℕ}

theorem shift_bound (h : Bound (n+1) P) : Bound n P.shiftLeft := by
  intro j hj
  rw [YoungDiagram.colLen_shiftLeft]
  exact h _ (Nat.succ_le_succ hj)

/-- For C* the surviving cuts are precisely the cuts beyond column zero. -/
theorem stepC_cuts (hp : Bound (n+1) P) (hq : Bound (n+1) Q)
    (a : PaperC P Q) (b : PaperD P Q.shiftLeft) :
    stepC a b ↔ ∀ k : Fin n, (paperD hp (shift_bound hq) b).t k =
      (paperC hp hq a).t k.succ := by
  rw [stepC_iff]
  have hb := (shift_bound hq).of_vertical (midD _ _ b).prop.2
  have ha := shift_bound (hq.of_vertical (midC _ _ a).prop.2)
  have he (k : Fin n) : (paperC hp hq a).t k.succ =
      (midC _ _ a).val.shiftLeft.colLen k.val :=
    (YoungDiagram.colLen_shiftLeft _ _).symm
  simp only [he]
  exact ⟨fun h k ↦ congrArg (fun Y : YoungDiagram ↦ Y.colLen k.val) h, hb.ext ha⟩

/-- For D* all right cuts are retained, also for n = 0. -/
theorem stepD_cuts (hp : Bound (n+1) P) (hq : Bound n Q)
    (a : PaperD P Q) (b : PaperC P.shiftLeft Q) :
    stepD a b ↔ (paperC (shift_bound hp) hq b).t = (paperD hp hq a).t := by
  rw [stepD_iff]
  have hb := hq.of_vertical (midC _ _ b).prop.2
  have ha := hq.of_vertical (midD _ _ a).prop.2
  exact ⟨fun h ↦ congrArg (fun Y : YoungDiagram ↦ columns Y n) h,
    fun h ↦ hb.ext ha (fun k ↦ congrFun h k)⟩

end BMSZ.Counting.Pieri.Paper

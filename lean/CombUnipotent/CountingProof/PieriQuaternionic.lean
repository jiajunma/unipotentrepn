import CombUnipotent.CountingProof.PieriBad

/-! # The free intermediate diagram in the two quaternionic Pieri rules -/

namespace BMSZ.Counting.Pieri
open Orbit (Signs)
variable {P Q : YoungDiagram}

def onlySR (s r : Bool) : DRCSymbol → Prop
  | .dot => True
  | .s => s
  | .r => r
  | .c | .d => False

abbrev CPath (P Q : YoungDiagram) :=
  Path P Q (onlySR false false) (onlySR true true)

abbrev DPath (P Q : YoungDiagram) :=
  Path P Q (onlySR true false) (onlySR false true)

abbrev MiddleC (P Q : YoungDiagram) :=
  {T : YoungDiagram // Vertical P T ∧ Vertical T Q}

abbrev MiddleD (P Q : YoungDiagram) :=
  {T : YoungDiagram // Vertical T P ∧ Vertical T Q}

theorem v_refl (P : YoungDiagram) : Vertical P P :=
  fun _ ↦ ⟨le_rfl,Nat.le_succ _⟩

theorem h_refl (P : YoungDiagram) : Horizontal P P :=
  fun _ ↦ ⟨le_rfl,Nat.le_succ _⟩

theorem sr_last {s r : Bool} {t : Chain P} (h : t.Allows (onlySR s r)) :
    t.r = P ∧ t.c = P := by
  have hc := h.2.2.2 id
  exact ⟨(hc.trans (h.2.2.1 id)).symm,hc.symm⟩

theorem c_base (w : CPath P Q) :
    w.left.dot = P ∧ w.left.s = P ∧ w.right.dot = P := by
  have hs := w.leftOK.1 (by simp [onlySR])
  have hr := w.leftOK.2.1 (by simp [onlySR])
  have hl := (sr_last w.leftOK).1
  have hd := (hr.trans hs).symm.trans hl
  exact ⟨hd,hr.symm.trans hl,w.base.symm.trans hd⟩

def middleC (w : CPath P Q) : MiddleC P Q :=
  ⟨w.right.s,by simpa only [(c_base w).2.2] using w.right.addS,
    by simpa only [(sr_last w.rightOK).1] using w.right.addR⟩

def middleD (w : DPath P Q) : MiddleD P Q := by
  have hs := w.leftOK.2.1 (by simp [onlySR])
  have hr := w.rightOK.1 (by simp [onlySR])
  refine ⟨w.left.dot,?_,?_⟩
  · have he := hs.symm.trans (sr_last w.leftOK).1
    simpa only [he] using w.left.addS
  · have he := hr.trans w.base.symm
    have ht := w.right.addR
    rw [he,(sr_last w.rightOK).1] at ht
    exact ht

def pathC (u : MiddleC P Q) : CPath P Q where
  left := ⟨P,P,P,P,v_refl _,v_refl _,h_refl _,h_refl _⟩
  right := ⟨P,u.val,Q,Q,u.prop.1,u.prop.2,h_refl _,h_refl _⟩
  base := rfl
  leftOK := ⟨fun _ ↦ rfl,fun _ ↦ rfl,fun _ ↦ rfl,fun _ ↦ rfl⟩
  rightOK := ⟨fun h ↦ (h rfl).elim,fun h ↦ (h rfl).elim,fun _ ↦ rfl,fun _ ↦ rfl⟩

def pathD (u : MiddleD P Q) : DPath P Q where
  left := ⟨u.val,P,P,P,u.prop.1,v_refl _,h_refl _,h_refl _⟩
  right := ⟨u.val,u.val,Q,Q,v_refl _,u.prop.2,h_refl _,h_refl _⟩
  base := rfl
  leftOK := ⟨fun h ↦ (h rfl).elim,fun _ ↦ rfl,fun _ ↦ rfl,fun _ ↦ rfl⟩
  rightOK := ⟨fun _ ↦ rfl,fun h ↦ (h rfl).elim,fun _ ↦ rfl,fun _ ↦ rfl⟩

def middleEquivC (P Q : YoungDiagram) : CPath P Q ≃ MiddleC P Q where
  toFun := middleC
  invFun := pathC
  left_inv w := by
    obtain ⟨hd,hs,hq⟩ := c_base w
    obtain ⟨hl,hc⟩ := sr_last w.leftOK
    obtain ⟨hr,hb⟩ := sr_last w.rightOK
    exact Path.ext (Chain.ext hd.symm hs.symm hl.symm hc.symm)
      (Chain.ext hq.symm rfl hr.symm hb.symm)
  right_inv _ := rfl

def middleEquivD (P Q : YoungDiagram) : DPath P Q ≃ MiddleD P Q where
  toFun := middleD
  invFun := pathD
  left_inv w := by
    obtain ⟨hl,hc⟩ := sr_last w.leftOK
    obtain ⟨hr,hb⟩ := sr_last w.rightOK
    have hs := w.leftOK.2.1 (by simp [onlySR])
    have ht := w.rightOK.1 (by simp [onlySR])
    exact Path.ext (Chain.ext rfl (hl.symm.trans hs) hl.symm hc.symm)
      (Chain.ext w.base (w.base.trans ht.symm) hr.symm hb.symm)
  right_inv _ := rfl

def signC (w : CPath P Q) : Signs :=
  (w.amount .dot + 2 * w.amount .r,w.amount .dot + 2 * w.amount .s)

def signD (_ : DPath P Q) : Signs := (P.card+Q.card,P.card+Q.card)

theorem middle_sign (w : CPath P Q) :
    signC w = (2*P.card + 2*(Q.card-(middleC w).val.card),
      2*P.card + 2*((middleC w).val.card-P.card)) := by
  obtain ⟨hd,hs,hq⟩ := c_base w
  simp only [signC,Path.amount,Chain.size,hd,hs,hq,(sr_last w.leftOK).1,
    (sr_last w.rightOK).1,middleC,Nat.sub_self,zero_add,two_mul]

end BMSZ.Counting.Pieri

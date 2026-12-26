import CombUnipotent.Specht.StageSame

/-! # A symmetric-group block contributes one strip on each side -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open Source Pieri
variable {col : Bool} {P Q : YoungDiagram}

/-- A single strip, recorded in the first or in the second position. -/
def singlePassage (second : Bool) (h : fits col P Q) :
    Passage col (!second) second Q where
  start := P
  mid := if second then P else Q
  one := by cases second; exact h; exact fits_refl _ _
  two := by cases second; exact fits_refl _ _; exact h
  skipOne := by cases second <;> simp
  skipTwo := by cases second <;> simp

theorem single_fits {b : Bool} (T : Passage col (!b) b P) : fits col T.start P := by
  cases b
  · exact cast (congrArg (fits col T.start) (T.skipTwo (by decide)).symm) T.one
  · have h := T.two
    rw [T.skipOne (by decide)] at h
    exact h

theorem single_eq {b : Bool} (T : Passage col (!b) b P) :
    singlePassage b (single_fits T) = T := by
  refine Passage.ext rfl ?_
  cases b
  · exact T.skipTwo (by decide)
  · exact (T.skipOne (by decide)).symm

abbrev Across (col : Bool) (a : ℕ) (P Q : YoungDiagram) :=
  Σ r : Fin (a+1), ↥(prior col r.val Q) × ↥(prior col (a-r.val) P)

def acrossStage {a : ℕ} (r : Bool) (x : Across col a P Q) :
    Slice col (.across r) a P Q := by
  let A := singlePassage r (prior_spec.mp x.2.2.prop).1
  let B := singlePassage (!r) (prior_spec.mp x.2.1.prop).1
  have h : (P.card - A.start.card) + (Q.card - B.start.card) = a := by
    change (P.card - x.2.2.val.card) + (Q.card - x.2.1.val.card) = a
    rw [(prior_spec.mp x.2.2.prop).2,(prior_spec.mp x.2.1.prop).2,
      Nat.sub_add_cancel (by omega : x.1.val ≤ a)]
  cases r <;> exact ⟨⟨A,B⟩,h⟩

theorem across_left {a : ℕ} (r : Bool) (x : Across col a P Q) :
    (acrossStage r x).val.left.start = x.2.2.val := by cases r <;> rfl

theorem across_right {a : ℕ} (r : Bool) (x : Across col a P Q) :
    (acrossStage r x).val.right.start = x.2.1.val := by cases r <;> rfl

def acrossEquiv (col r : Bool) (a : ℕ) (P Q : YoungDiagram) :
    Across col a P Q ≃ Slice col (.across r) a P Q := by
  refine Equiv.ofBijective (acrossStage r) ⟨?_,?_⟩
  · intro x y h
    have hl := (across_left r x).symm.trans ((congrArg (fun t ↦ t.val.left.start) h).trans
      (across_left r y))
    have hr := (across_right r x).symm.trans ((congrArg (fun t ↦ t.val.right.start) h).trans
      (across_right r y))
    have he : x.1 = y.1 := Fin.ext (by
      rw [← (prior_spec.mp x.2.1.prop).2,← (prior_spec.mp y.2.1.prop).2,hr])
    rcases x with ⟨i,⟨m,hm⟩,⟨s,hs⟩⟩
    rcases y with ⟨j,⟨n,hn⟩,⟨t,ht⟩⟩
    change i = j at he
    change m = n at hr
    change s = t at hl
    subst j n t
    rfl
  · rintro ⟨⟨l,b⟩,h⟩
    change (P.card - l.start.card) + (Q.card - b.start.card) = a at h
    let j : Fin (a+1) := ⟨Q.card-b.start.card,by omega⟩
    have hj : P.card-l.start.card = a-j.val := by dsimp [j]; omega
    have hl : fits col l.start P := by
      cases r
      · exact single_fits (b := false) l
      · exact single_fits (b := true) l
    have hb : fits col b.start Q := by
      cases r
      · exact single_fits (b := true) b
      · exact single_fits (b := false) b
    refine ⟨⟨j,⟨b.start,prior_spec.mpr ⟨hb,rfl⟩⟩,⟨l.start,prior_spec.mpr ⟨hl,hj⟩⟩⟩,?_⟩
    cases r
    · exact Subtype.ext (Stage.ext (single_eq (b := false) l) (single_eq (b := true) b))
    · exact Subtype.ext (Stage.ext (single_eq (b := true) l) (single_eq (b := false) b))

end BMSZ.Counting.Wreath

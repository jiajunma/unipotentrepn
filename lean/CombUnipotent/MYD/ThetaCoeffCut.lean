import CombUnipotent.MYD.StarMarkDescent
import CombUnipotent.MYD.TypedThetaTarget

/-! # Marking compatibility for the truncations in (9.31) and (9.32)

A cut with nonnegative multiplicities never changes the negative
part of the marked first pair. Together with the signed row functions
and all remaining marks this property also suffices, including when
one or both first pairs vanish.
-/

namespace BMSZ.Orbit.MYD.Theta
open SYD _root_.ILS
variable {E F G : ILS} {a : Signs} {j : ℤ}

/-- The negative part of the two marked multiplicities at length one. -/
def negMark (E : ILS) : ℤ × ℤ := (min (mark E).1 0,min (mark E).2 0)

/-- The part of the marked cut test independent of both the cut size
and the signed diagram. -/
def CutMarks (E G : ILS) : Prop :=
  negMark E = negMark G ∧ ILS.marked E.tail = ILS.marked G.tail

theorem mark_tail_iff : E.marked = G.marked ↔
    mark E = mark G ∧ ILS.marked E.tail = ILS.marked G.tail := by
  have he (X : ILS) (i : ℕ) : X.markedRows (i+1) = ILS.markedRows X.tail i := by
    cases X <;> rfl
  rw [ILS.marked_eq,ILS.marked_eq]
  refine ⟨fun h ↦ ⟨h 0,fun i ↦ by rw [← he,← he,h]⟩,?_⟩
  rintro ⟨h₀,ht⟩ (_|i)
  · exact h₀
  · rw [he,he,ht]

theorem marked_T_iff (j : ℤ) :
    (E.charTwistCM j).marked = G.marked ↔ E.marked = (G.charTwistCM j).marked := by
  have hc {X Y : ILS} (h : X.marked = Y.marked) :
      (X.charTwistCM j).marked = (Y.charTwistCM j).marked :=
    ILS.of_pad (f := fun Z ↦ (Z.charTwistCM j).marked)
      (fun Z ↦ by rw [charTwistCM_pad,pad_marked]) h
  exact ⟨fun h ↦ by simpa only [charTwistCM_involutive] using hc h,
    fun h ↦ by simpa only [charTwistCM_involutive] using hc h⟩

theorem marked_point_congr (h : E.marked = G.marked) :
    point E.unmark = point G.unmark := by
  simpa only [forgetPoint_eq] using congrArg forgetPoint h

theorem cut_marked_iff :
    E.contains (intPair a) ∧ (E.truncate (intPair a)).marked = G.marked ↔
    (a ≤ hd E.unmark ∧ point G.unmark = point (remove E.unmark a)) ∧ CutMarks E G := by
  have ht : (E.truncate (intPair a)).tail = E.tail := by cases E <;> rfl
  constructor
  · rintro ⟨hc,he⟩
    obtain ⟨ha,hp⟩ := contains_unmark hc
    have hm := (mark_tail_iff.mp he).1
    have hl := (mark_tail_iff.mp he).2
    rw [ht] at hl
    refine ⟨⟨ha,(marked_point_congr he).symm.trans hp⟩,?_,hl⟩
    rw [negMark,negMark,← hm]
    cases E with
    | nil => rfl
    | cons z E =>
      simp only [mark,ILS.truncate,ILS.contains,intPair,List.getD,List.getElem?_cons_zero,
        Option.getD_some,Prod.ext_iff] at hc ⊢
      omega
  · rintro ⟨⟨ha,hp⟩,hn,hl⟩
    have hh := point_head hp
    rw [remove,hd_cons,← abs_mark,← abs_mark] at hh
    rw [← abs_mark] at ha
    obtain ⟨h₁,h₂⟩ := ha
    simp only [negMark,absPair,Prod.ext_iff,Prod.fst_sub,Prod.snd_sub] at hn hh h₁ h₂
    rw [mark_tail_iff,ht]
    refine ⟨?_,?_,hl⟩
    · cases E with
      | nil =>
        have he : mark [] = (0,0) := rfl
        rw [he] at h₁ h₂
        simp only [ILS.contains,intPair,Prod.ext_iff]; omega
      | cons z E =>
        have he : mark (z :: E) = z := rfl
        rw [he] at hn hh h₁ h₂
        simp only [ILS.contains,intPair]; omega
    · cases E with
      | nil =>
        have he : mark [] = (0,0) := rfl
        rw [he] at hn hh h₁ h₂
        rw [ILS.truncate,he,Prod.ext_iff]; omega
      | cons z E =>
        have he : mark (z :: E) = z := rfl
        rw [he] at hn hh h₁ h₂
        change (z.1 - a.1,z.2 - a.2) = mark G
        rw [Prod.ext_iff]; omega

theorem unmark_tail (E : ILS) : ILS.unmark E.tail = E.unmark.tail := by cases E <;> rfl

/-- Pulling back either character makes the same signed cut visible. -/
theorem cut_tail_iff (hu : G.unmark = F.unmark.tail) :
    E.contains (intPair a) ∧ (E.truncate (intPair a)).marked = G.marked ↔
    CutTail a E.unmark F.unmark ∧ CutMarks E G := by
  rw [cut_marked_iff,hu,CutTail]

/-- The split forced by signed descent has total size equal to the
difference between the source size and the naive descent size. -/
theorem split_size {xs : DualPart} {δ : ℕ}
    (h : Descends F.unmark E.unmark) (hp : xs.SortedGE)
    (hs : HasShape E.unmark (DualPart.addFirst δ xs.tail)) (ht : HasShape F.unmark xs) :
    let a := sig E.unmark - sig F.unmark.tail
    a.1 + a.2 = δ := by
  have hh : HasShape F.unmark.tail xs.tail := by
    intro i
    have hu := ht (i+1)
    rwa [get_tail,tail_cols,get_tail xs] at hu
  have h₁ := hs.size (addFirst_sorted hp.pairwise.tail.sortedGE _)
  rw [DualPart.sum_addFirst] at h₁
  have h₂ := hh.size hp.pairwise.tail.sortedGE
  have h₃ := sig_total E.unmark
  have h₄ := sig_total F.unmark.tail
  have h₅ := h.cut.sign
  simp only [Prod.ext_iff,Prod.fst_add,Prod.snd_add] at h₅
  omega

end BMSZ.Orbit.MYD.Theta

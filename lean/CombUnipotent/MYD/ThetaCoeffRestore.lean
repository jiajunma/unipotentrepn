import CombUnipotent.MYD.ThetaCoeffCut

/-! # The inverse of a nonnegative truncation on marked row functions -/

namespace BMSZ.Orbit.MYD.Theta
open BMSZ.Analysis SYD _root_.ILS
variable {s : Kind} {E G : ILS} {a w : Signs} {xs : DualPart}

/-- Restore the removed rows at length one, with positive marks. -/
def restore (a : Signs) (G : ILS) : ILS := (intPair a + mark G) :: G.tail

/-- A coordinate with negative mark cannot have lost a positive number of rows. -/
def Restorable (a : Signs) (G : ILS) : Prop :=
  (a.1 = 0 ∨ 0 ≤ (mark G).1) ∧ (a.2 = 0 ∨ 0 ≤ (mark G).2)

theorem restore_iff :
    E.contains (intPair a) ∧ (E.truncate (intPair a)).marked = G.marked ↔
      Restorable a G ∧ E.marked = (restore a G).marked := by
  have hh : E.marked = (restore a G).marked ↔
      mark E = intPair a + mark G ∧ ILS.marked E.tail = ILS.marked G.tail := mark_tail_iff
  have ht : (E.truncate (intPair a)).tail = E.tail := by cases E <;> rfl
  rw [mark_tail_iff,ht,hh,Restorable,← and_assoc,← and_assoc]
  apply and_congr_left'
  cases E with
  | nil =>
    have he : mark [] = (0,0) := rfl
    rw [ILS.truncate,he]
    simp only [ILS.contains,intPair,Prod.ext_iff,Prod.fst_add,Prod.snd_add]
    omega
  | cons z E =>
    have he : mark (z :: E) = z := rfl
    have hc : mark (ILS.truncate (z :: E) (intPair a)) = (z.1 - a.1,z.2 - a.2) := rfl
    rw [he,hc]
    simp only [ILS.contains,intPair,Prod.ext_iff,Prod.fst_add,Prod.snd_add]
    omega

theorem restore_unmark (ha : Restorable a G) :
    (restore a G).unmark = (a + hd G.unmark) :: G.unmark.tail := by
  rw [restore,unmark_cons,unmark_tail,← abs_mark]
  congr 1
  simp only [Restorable,intPair,absPair,Prod.ext_iff,Prod.fst_add,Prod.snd_add] at ha ⊢
  omega

theorem restore_typed (hg : Typed s G) (ha : RowOK s a) (hr : Restorable a G) :
    Typed s (restore a G) := by
  have ht : Typed s.dual G.tail := by
    cases G with
    | nil => trivial
    | cons _ _ => exact hg.2
  refine ⟨⟨?_,?_⟩,ht⟩
  · have hh := restore_unmark hr
    rw [restore,unmark_cons,List.cons.injEq] at hh
    rw [hh.1]
    exact ha.add hg.signed.head
  · rcases hg.head.2 with h|h
    · exact .inl h
    · exact .inr ⟨add_nonneg (Int.natCast_nonneg _) h.1,add_nonneg (Int.natCast_nonneg _) h.2⟩

theorem restore_point (hr : Restorable a G) :
    point (restore a G).unmark = point (SYD.augment a G.unmark) := by
  rw [restore_unmark hr,← point_pad (SYD.augment a G.unmark),hd_augment,tail_augment]

theorem restore_sig (hr : Restorable a G) :
    sig (restore a G).unmark = a + sig G.unmark :=
  (fc_sig_congr (restore_point hr)).2.trans (sig_augment _ _)

theorem restore_shape (hr : Restorable a G) (hs : HasShape G.unmark xs) :
    HasShape (restore a G).unmark (DualPart.addFirst (a.1+a.2) xs) := by
  rw [restore_unmark hr]
  intro i
  cases i with
  | zero =>
    have hh : first (cols G.unmark) = first xs := hs 0
    rw [first_cols,rows_split G.unmark] at hh
    change rows (_ :: _) = first _
    rw [rows,first_addFirst]
    simp only [Prod.fst_add,Prod.snd_add]; omega
  | succ i =>
    have hh := hs (i+1)
    rw [get_tail,tail_cols,get_tail xs] at hh
    rw [get_tail,tail_cols,List.tail_cons,get_tail (DualPart.addFirst _ _),tail_addFirst]
    exact hh

/-- On the prescribed target tail the restored diagram is already in
the exact source fibre, including its width as a row function. -/
theorem restore_source (hp : xs.SortedGE) (hg : Typed s G) (hs : HasShape G.unmark xs.tail)
    (hw : RowOK s w) (hl : sig G.unmark ≤ w)
    (hr : Restorable (w - sig G.unmark) G) :
    generator (restore (w - sig G.unmark) G) ∈
      markedFibre s (DualPart.momentDescent xs (w.1+w.2)) w := by
  have ht := (sig_total G.unmark).trans (hs.size hp.pairwise.tail.sortedGE)
  have he : (w - sig G.unmark).1 + (w - sig G.unmark).2 = w.1+w.2-xs.tail.sum := by
    obtain ⟨h₁,h₂⟩ := hl
    simp only [Prod.fst_sub,Prod.snd_sub]; omega
  refine ⟨_,restore_typed hg (hw.sub hg.signed.signature) hr,?_,?_,rfl⟩
  · rw [DualPart.momentDescent,← he]
    exact restore_shape hr hs
  · rw [restore_sig hr,add_comm,sub_add hl]

/-- Inverting a cut also supplies the signed descent relation. -/
theorem restore_signed_iff {F : ILS} (hu : G.unmark = F.unmark.tail) :
    CutTail a E.unmark F.unmark ∧ CutMarks E G ↔
      Restorable a G ∧ E.marked = (restore a G).marked :=
  (cut_tail_iff hu).symm.trans restore_iff

end BMSZ.Orbit.MYD.Theta

import CombUnipotent.MYD.StarMarkDefect

/-! # Shape calculation for (9.31) and (9.32) at arbitrary defect -/

namespace BMSZ.Orbit.MYD.Theta
open BMSZ.Analysis SYD _root_.ILS
variable {s : Kind} {xs : DualPart} {E : ILS} {F : SYD} {a : Signs}

/-- Truncating the full defect recovers the naive descent of the target. -/
theorem cut_shape (he : E.contains (intPair a))
    (hs : HasShape E.unmark (DualPart.addFirst (a.1 + a.2) xs)) :
    HasShape (E.truncate (intPair a)).unmark xs := by
  intro i
  cases i with
  | zero =>
    obtain ⟨ha,hp⟩ := contains_unmark he
    have hr := remove_rows ha
    have h₀ : first (cols E.unmark) = first (DualPart.addFirst (a.1 + a.2) xs) := hs 0
    rw [first_cols,first_addFirst] at h₀
    change first (cols _) = first xs
    rw [first_cols,rows_congr hp]
    omega
  | succ i =>
    have ht : (E.truncate (intPair a)).unmark.tail = E.unmark.tail := by cases E <;> rfl
    have hi := hs (i+1)
    rw [get_tail,get_tail (DualPart.addFirst _ _),tail_addFirst,tail_cols] at hi
    rw [get_tail,tail_cols,ht,get_tail xs]
    exact hi

/-- Recovering all other columns and the total size determines the first column. -/
theorem augment_shape (hxs : xs.SortedGE) (hh : HasShape F xs.tail)
    (hz : (sig (a :: F)).1 + (sig (a :: F)).2 = xs.sum) :
    HasShape (a :: F) xs := by
  intro i
  cases i with
  | zero =>
    rw [sig_total,cols,List.sum_cons,hh.size hxs.pairwise.tail.sortedGE] at hz
    have := sum_split xs
    change rows (a :: F) = first xs
    omega
  | succ i =>
    rw [get_tail,tail_cols,List.tail_cons,hh,get_tail xs]

/-- After removing the whole defect, both quaternionic types are in the
naive situation of §10.1. No regularity condition on the original descent. -/
theorem cut_situation (hq : quaternionic s) (hp : Partition (orthogonal s) xs)
    (ht : Typed s.dual E) (ha : RowOK s.dual a) (he : E.contains (intPair a))
    (hs : HasShape E.unmark (DualPart.addFirst (a.1 + a.2) xs.tail)) :
    Situation s xs (E.truncate (intPair a)).unmark := by
  have hh := cut_shape he hs
  have hsize := hh.size hp.sorted.pairwise.tail.sortedGE
  refine ⟨hp,(ht.truncate ((allowed_int _ _).mpr ha) he).signed,
    ⟨Or.inl hsize,by rwa [ite_eq_left hq]⟩,?_⟩
  rw [DualPart.momentDescent,hsize,Nat.sub_self,DualPart.addFirst_zero]
  exact hh

end BMSZ.Orbit.MYD.Theta

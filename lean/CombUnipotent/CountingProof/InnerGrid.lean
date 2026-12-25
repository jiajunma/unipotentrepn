import CombUnipotent.CountingProof.OddInner
import CombUnipotent.CountingProof.ShapeShiftCFull

/-! # The height and cell versions of Counting Lemma 10.3 agree -/

namespace DualPart.OddSwap
open ShapeShiftC

/-- C grid value for a column of height n with cumulative endpoints t,r,c. -/
def cell (t r c n i : ℕ) : ℕ :=
  if i < t then 0 else if i < r then 1 else if i < c then 2 else if i < n then 3 else 4

namespace Inner

variable {A : Inner} {E : Edge} {p : Grid} {X Y n i : ℕ}

def first (A : Inner) (m i : ℕ) := cell A.t A.r A.c (m+1) i

def second (A : Inner) (E : Edge) (n i : ℕ) := cell E.t A.nextR E.c n i

theorem prev_c (h : A.Fits E X Y) (hp : ∀ i, p i 0 = A.first Y i) :
    prev p Y 0 = 2 ↔ A.r < Y := by
  unfold Fits at h
  rw [prev]
  split
  · next hy => simp [hy]
  rw [hp,first,cell]
  split_ifs <;> (try simp only [false_iff,true_iff]) <;> omega

theorem last_dot (hp : ∀ i, p i 0 = A.first Y i) :
    p Y 0 = 0 ↔ Y < A.t := by
  rw [hp,first,cell]
  split_ifs <;> simp only [false_iff,true_iff] <;> omega

theorem second_r (he : E.Small Y) (hq : p Y 1 = A.second E n Y) :
    p Y 1 = 1 ↔ Y < A.nextR := by
  unfold Edge.Small at he
  rw [hq,second,cell]
  split_ifs <;> omega

theorem up_top (h : A.Fits E X Y) (hlt : Y < X) (hp : ∀ i, p i 0 = A.first Y i) (hi : i < Y) :
    upCol p Y X i = (raise X Y A).first X i := by
  have hu : upCol p Y X i = if i < A.t then 0 else 1 := by
    unfold Fits at h
    rw [upCol,ite_eq_left hi,hp,first,cell]
    split_ifs <;> omega
  rw [hu]
  unfold Fits at h
  unfold raise
  split_ifs <;> simp only [first,cell] <;> split_ifs <;> omega

theorem up_middle (h : A.Fits E X Y) (he : E.Small Y) (hlt : Y < X)
    (hi : Y ≤ i) (hi' : i+1 < X) :
    upCol p Y X i = (raise X Y A).first X i := by
  have ha := fits_raise hlt he h
  unfold Fits at ha
  rw [upCol,ite_eq_right (not_lt.mpr hi),ite_eq_left hi',first,cell]
  split_ifs <;> omega

theorem up_penult (h : A.Fits E X Y) (he : E.Small Y) (hlt : Y < X)
    (hp : ∀ i, p i 0 = A.first Y i) (hq : p Y 1 = A.second E n Y) :
    penult p Y = (raise X Y A).first X (X-1) := by
  have ha := fits_raise hlt he h
  have hb : (raise X Y A).r < X ↔ A.r < Y ∨ Y < A.t ∧ ¬Y < A.nextR := by
    unfold Fits at h
    unfold raise
    split_ifs <;> simp only <;> omega
  have hc : penult p Y = if (raise X Y A).r < X then 2 else 1 := by
    simp only [penult,prev_c h hp,last_dot hp,ne_eq,second_r he hq,hb]
  unfold Fits at ha
  rw [hc,first,cell]
  split_ifs <;> omega

theorem up_last (h : A.Fits E X Y) (hlt : Y < X) (hp : ∀ i, p i 0 = A.first Y i) :
    last p Y = (raise X Y A).first X X := by
  unfold Fits at h
  rw [last,hp,first,cell]
  unfold raise
  split_ifs <;> simp only [first,cell] <;> split_ifs <;> first | contradiction | omega

theorem up_first (h : A.Fits E X Y) (he : E.Small Y) (hlt : Y < X)
    (hp : ∀ i, p i 0 = A.first Y i) (hq : p Y 1 = A.second E n Y) :
    up p Y X i 0 = (raise X Y A).first X i := by
  change upCol p Y X i = _
  by_cases hi : i < Y
  · exact up_top h hlt hp hi
  by_cases hj : i+1 < X
  · exact up_middle h he hlt (le_of_not_gt hi) hj
  rw [upCol,ite_eq_right hi,ite_eq_right hj]
  split
  · rw [show i = X-1 by omega]
    exact up_penult h he hlt hp hq
  split
  · next hx => subst i; exact up_last h hlt hp
  · have ha := fits_raise hlt he h
    unfold Fits at ha
    rw [first,cell]
    split_ifs <;> omega

theorem up_second (h : A.Fits E X Y) (he : E.Small Y) (hp : ∀ i, p i 1 = A.second E n i) :
    up p Y X i 1 = (raise X Y A).second E n i := by
  have hs : (raise X Y A).nextR = min Y A.nextR := by
    unfold Fits at h
    unfold raise
    split_ifs <;> simp only <;> omega
  unfold Edge.Small at he
  unfold Fits at h
  by_cases hi : i = Y
  · subst i
    simp only [up,patch,one_ne_zero,↓reduceIte,and_self,hp,second,hs,cell]
    split_ifs <;> omega
  · simp only [up,patch,one_ne_zero,↓reduceIte,hi,and_false,hp,second,hs,cell]
    split_ifs <;> omega

end Inner
end DualPart.OddSwap

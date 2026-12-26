import CombUnipotent.CountingProof.AEnumerate
import CombUnipotent.Orbit.SignedInduction
import CombUnipotent.Orbit.LeviTransitivity

/-! # Signed extensions by a single unitary Levi block -/

namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD Finset

variable {k : ℕ} {E F G : SYD} {a b c : Signs} {bs : DualPart}

/-- Lengthen the k longest rows by two, retaining their
primitive signs. Equal lengths at the cut may split. The signs of the new
rows of length two are unrestricted. -/
inductive Extends (k : ℕ) : SYD → SYD → Prop
  | new (E : SYD) (a : Signs) (h : a.1 + a.2 + rows E = k) :
      Extends k E ((0,0) :: a :: E)
  | split (E : SYD) (b c : Signs) (hs : 0 < b.1 + b.2)
      (h : c.1 + c.2 + rows E = k) :
      Extends k ((b+c) :: E) (b :: (0,0) :: c :: E)
  | strip {E F : SYD} (a : Signs) (h : k < rows E) (t : Extends k E F) :
      Extends k (a :: E) (a :: F)

/-- Drop the two inserted columns and reunite the two pieces at the cut. -/
def erase (k : ℕ) : SYD → SYD
  | [] => []
  | a :: F =>
    if rows (a :: F) ≤ k then F.tail
    else if rows F ≤ k then (a + hd F.tail) :: F.tail.tail
    else a :: erase k F

namespace Extends
variable (t : Extends k E F)

include t in
theorem height : rows F = max k (rows E) := by
  induction t with
  | new E a h => simp only [rows]; omega
  | split E b c hs h => simp only [rows,Prod.fst_add,Prod.snd_add]; omega
  | strip a h _ ih => simp only [rows]; omega

include t in
theorem recover : erase k F = E := by
  induction t with
  | new E a h =>
    rw [erase,ite_eq_left (by simp only [rows]; omega)]
    rfl
  | split E b c hs h =>
    rw [erase,ite_eq_right (by simp only [rows]; omega),ite_eq_left (by simp only [rows]; omega)]
    rfl
  | @strip E F a h t ih =>
    have hh := t.height
    rw [erase,ite_eq_right (by simp only [rows]; omega),ite_eq_right (by omega),ih]

include t in
theorem source (s : Extends k G F) : E = G := t.recover.symm.trans s.recover

include t in
theorem first_unchanged (hr : k ≤ rows E) : fc F = fc E := by
  induction t with
  | new E a h => apply Prod.ext <;> simp only [fc] <;> omega
  | split E b c hs h =>
    simp only [fc,Prod.fst_add,Prod.snd_add,Prod.mk.injEq]
    omega
  | strip a h _ ih => simp only [fc,ih h.le]

include t in
theorem signature : sig F = addPair (sig E) k := by
  induction t with
  | new E a h => rw [sig_pair]; simp only [addPair,Prod.mk.injEq]; omega
  | split E b c hs h =>
    rw [sig_pair]
    simp only [sig,rows,Prod.fst_add,Prod.snd_add,addPair,Prod.mk.injEq]
    omega
  | strip a h t ih =>
    simp only [sig,ih,t.first_unchanged h.le,addPair,Prod.mk.injEq]
    omega

include t in
theorem perm : F.cols.Perm (k :: k :: E.cols) := by
  induction t with
  | new E a h => simp [cols,rows,h]
  | split E b c hs h =>
    have he : rows (b :: (0,0) :: c :: E) = rows ((b+c) :: E) := by
      simp only [rows,Prod.fst_add,Prod.snd_add]
      omega
    simp only [cols,he,show rows ((0,0) :: c :: E) = k by simp [rows,h],
      show rows (c :: E) = k from h]
    exact (List.Perm.swap _ _ _).trans (.cons _ (.swap _ _ _))
  | @strip E F a h t ih =>
    have hr : rows (a :: F) = rows (a :: E) := by
      rw [rows,rows,t.height,max_eq_right h.le]
    rw [cols,cols,hr]
    exact (ih.cons _).trans ((List.Perm.swap _ _ _).trans (.cons _ (.swap _ _ _)))

include t in
theorem columns : F.cols = glRaw E.cols [k] := by
  apply List.Perm.eq_of_pairwise' F.sorted.pairwise (glRaw_sorted _ _).pairwise
  have hp := glRaw_step E.cols k []
  rw [glRaw_nil E.sorted] at hp
  exact t.perm.trans hp.symm

end Extends

end BMSZ.TypeA.Induction

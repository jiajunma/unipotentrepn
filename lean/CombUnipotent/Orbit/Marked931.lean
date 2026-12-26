import CombUnipotent.Orbit.Shape931
import CombUnipotent.Orbit.Example931

/-! # Signed support of the marked operation (9.31), including either character twist -/

noncomputable section

namespace BMSZ.Orbit.SYD.Augmentation
open BMSZ.Analysis (Kind)

variable {s : Kind} {E F : SYD} {z a : Signs} {d k : ℕ}

variable {X : ILS} {xs : DualPart}

theorem same_shape (he : point E = point F) (hh : HasShape F xs) : HasShape E xs := by
  intro i
  refine Eq.trans ?_ (hh i)
  clear hh
  induction i generalizing E F with
  | zero =>
    change first (cols E) = first (cols F)
    rw [first_cols,first_cols,rows_congr he]
  | succ i ih =>
    rw [get_tail,get_tail (cols F),tail_cols,tail_cols]
    exact ih (point_tail he)

def markedOutput (X : ILS) (a : Signs) (k : ℕ) (j : ℤ) : ILS :=
  ILS.augment (intPair a) ((X.truncate (intPair (eqPair k))).charTwistCM j)

theorem forget (hc : X.contains (intPair (eqPair k))) (a : Signs) (j : ℤ) :
    point (markedOutput X a k j).unmark = point (a :: remove X.unmark (eqPair k)) := by
  rw [markedOutput,ILS.augment,unmark_cons,abs_int,ILS.unmark_T]
  exact point_cons (contains_unmark hc).2 _

theorem marked_balance (hc : X.contains (intPair (eqPair k))) (ha : RowOK s a)
    (hw : a + base X.unmark = z + eqPair d) (j : ℤ) :
    sig (markedOutput X a k j).unmark + eqPair (2*k) = z + eqPair d := by
  rw [(fc_sig_congr (forget hc a j)).2]
  exact balance (s := s) (E := X.unmark) (run_iff.mpr ⟨(contains_unmark hc).1,a,ha,hw,rfl⟩)

theorem marked_shape (hc : X.contains (intPair (eqPair k))) (ha : RowOK s a)
    (hw : a + base X.unmark = z + eqPair (2*k)) (j : ℤ) (hs : xs.SortedGE)
    (hn : z.1+z.2 = xs.sum) (hz : HasShape X.unmark (DualPart.addFirst (2*k) xs.tail)) :
    sig (markedOutput X a k j).unmark = z ∧ HasShape (markedOutput X a k j).unmark xs := by
  have he := marked_balance hc ha hw j
  constructor
  · simp only [Prod.ext_iff,Prod.fst_add,Prod.snd_add] at he ⊢
    omega
  · apply same_shape (forget hc a j)
    exact shape (s := s) hs hn hz (run_iff.mpr ⟨(contains_unmark hc).1,a,ha,hw,rfl⟩)

/-- In each of the first three branches of (9.31), the defect is
even for an actual signed input and a signed target. -/
theorem even (hs : oddFree s) (ht : Typed s.dual E) (hf : Typed s F) :
    ∃ k, (cols E).sum - (cols F.tail).sum = 2*k := by
  have ho : oddFree s.dual = false := by rw [oddFree_dual,hs]; rfl
  have h₁ := ht.balanced ho
  have h₂ := hf.tail.balanced ho
  have h₃ := sig_total F.tail
  have h₄ := sig_total E
  exact ⟨(sig E).1 - (sig F.tail).1,by omega⟩

end BMSZ.Orbit.SYD.Augmentation

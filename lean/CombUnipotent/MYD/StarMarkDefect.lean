import CombUnipotent.MYD.TypedThetaComparison
import CombUnipotent.MYD.StarMarkLift

/-! # Signature audit for arbitrary defect in Construction (9.31)

The diagonal truncation removes k from each component of the signature
and k from each component of the first column. Both losses contribute
to the signature of the augmented diagram.
-/

namespace BMSZ.Orbit.MYD.Theta
open SYD _root_.ILS
variable {k d : ℕ} {E : ILS} {z a : Signs}

/-- The signature after growing every surviving row by one box. -/
theorem base_cut (h : E.contains (intPair a)) :
    base (E.truncate (intPair a)).unmark + eqPair (a.1 + a.2) = base E.unmark := by
  cases E with
  | nil =>
    simp [ILS.contains,intPair] at h
    simp [h,ILS.truncate,eqPair]
  | cons x E =>
    obtain ⟨_,hp⟩ := removed_abs (x := x.1) (a := a.1) h.1
    obtain ⟨_,hq⟩ := removed_abs (x := x.2) (a := a.2) h.2
    have ha := (contains_unmark h).1
    obtain ⟨hu,hv⟩ := ha
    simp only [unmark_cons,hd_cons,absPair] at hu hv
    simp only [ILS.truncate,intPair,unmark_cons,base_cons,absPair,hp,hq,eqPair,
      Prod.ext_iff,Prod.fst_add,Prod.snd_add]
    omega

/-- Moving the computation of the weight past the cut costs the full defect. -/
theorem bdWeight_cut (h : E.contains ((k : ℤ),k)) (p q : ℤ) (d : ℕ) :
    bdWeight p q (d + 2*k) E = bdWeight p q d (E.truncate ((k : ℤ),k)) := by
  have hb := base_cut (a := (k,k)) h
  simp only [intPair,base,Prod.ext_iff,eqPair,Prod.fst_add,Prod.snd_add] at hb
  simp only [bdWeight,unmark_sig,unmark_fc,Prod.ext_iff]
  omega

/-- The signature of every surviving term with arbitrary additive correction d. -/
theorem bdWeight_balance (h : E.contains ((k : ℤ),k))
    (hw : bdWeight z.1 z.2 d E = Augment.double a) :
    sig (a :: (E.truncate ((k : ℤ),k)).unmark) + eqPair (2*k) = z + eqPair d := by
  have hb := base_cut (a := (k,k)) h
  simp only [intPair,base,Prod.ext_iff,eqPair,Prod.fst_add,Prod.snd_add] at hb
  simp only [bdWeight,unmark_sig,unmark_fc,Augment.double,Prod.ext_iff] at hw
  simp only [sig_cons,base,eqPair,Prod.ext_iff,Prod.fst_add,Prod.snd_add]
  omega

theorem bdWeight_target (h : E.contains ((k : ℤ),k))
    (hw : bdWeight z.1 z.2 d E = Augment.double a) :
    sig (a :: (E.truncate ((k : ℤ),k)).unmark) = z ↔ d = 2*k := by
  have hb := bdWeight_balance h hw
  simp only [Prod.ext_iff,eqPair,Prod.fst_add,Prod.snd_add] at hb ⊢
  omega

/-- In the published formula d = k. A nonzero output loses k in both coordinates. -/
theorem bdWeight_printed (h : E.contains ((k : ℤ),k))
    (hw : bdWeight z.1 z.2 k E = Augment.double a) :
    sig (a :: (E.truncate ((k : ℤ),k)).unmark) + eqPair k = z := by
  have hb := bdWeight_balance h hw
  simp only [Prod.ext_iff,eqPair,Prod.fst_add,Prod.snd_add] at hb ⊢
  omega

end BMSZ.Orbit.MYD.Theta

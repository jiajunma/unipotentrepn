import CombUnipotent.CrossAction.CanonicalSelfDual
import CombUnipotent.CrossAction.CanonicalSpan

/-! # The difference of the two bar operations obeys the standard generator relations -/

noncomputable section

namespace BMSZ.Counting.CrossAction
open Module Finset
open scoped Classical TensorProduct LaurentPolynomial

namespace Canonical

open LaurentPolynomial (invert)
open Table

variable {A B I : Type} [Fintype A] [Fintype B]
    {H : I → A → A → Ring} {K : I → B → B → Ring}
    {m : A ↪ B} {b : Table A} {t : Table B}

/-- Equality of standard actions only. No generating set of initial
vectors and no equality of bar columns is part of the data. -/
structure Matched (m : A ↪ B) (b : Table A) (t : Table B)
    (H : I → A → A → Ring) (K : I → B → B → Ring) : Prop where
  columns : ∀ s i, place m (H s i) = K s (m i)
  left : ∀ s, b.SelfDual (H s)
  right : ∀ s, t.SelfDual (K s)

theorem act_sub (h : A → A → Ring) (x y : A → Ring) :
    act h (x-y) = act h x - act h y := by
  ext i : 1
  simp only [act,Pi.sub_apply,sub_mul,sum_sub_distrib]

def diff (m : A ↪ B) (b : Table A) (t : Table B) (x : A → Ring) :=
  place m (b.bar x) - t.bar (place m x)

theorem diff_seed (i : A) :
    diff m b t (seed i) = place m (b.B i) - t.B (m i) := by
  rw [diff,bar_seed,place_seed,bar_seed]

theorem diff_add (x y : A → Ring) :
    diff m b t (x + y) = diff m b t x + diff m b t y := by
  simp only [diff,Table.add,place_add]
  abel

theorem diff_smul (c : Ring) (x : A → Ring) :
    diff m b t (c • x) = invert c • diff m b t x := by
  rw [diff,diff,place_smul,bar_smul,place_smul,bar_smul,smul_sub]

theorem diff_sub (x y : A → Ring) :
    diff m b t (x - y) = diff m b t x - diff m b t y := by
  have h := diff_add (m := m) (b := b) (t := t) x ((-1 : Ring) • y)
  rw [diff_smul] at h
  simpa [sub_eq_add_neg] using h

theorem Matched.move (a : Matched m b t H K) (s : I) (x : A → Ring) :
    diff m b t (act (H s) x) = act (K s) (diff m b t x) := by
  rw [diff,diff,(a.left s).commutes,act_sub,place_act (a.columns s),
    place_act (a.columns s),(a.right s).commutes]

end Canonical

end BMSZ.Counting.CrossAction

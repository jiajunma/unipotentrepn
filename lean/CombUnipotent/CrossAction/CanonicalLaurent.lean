import CombUnipotent.CrossAction.KLV
import Mathlib.Algebra.Polynomial.Laurent

/-! # Uniqueness of a bar-invariant lift with only negative lower powers -/

noncomputable section

namespace BMSZ.Counting.CrossAction
open Module Finset
open scoped Classical TensorProduct LaurentPolynomial

namespace Canonical

/-- Normalized standard coordinates use the variable v with q = v². -/
abbrev Ring := LaurentPolynomial ℤ

/-- Strictly negative powers. This condition is independent of the
choice of an order refining length. -/
def Negative (x : Ring) := ∀ n : ℤ, 0 ≤ n → x.coeff n = 0

theorem Negative.zero : Negative 0 := by
  intro n hn
  rfl

theorem Negative.sub {x y : Ring} (hx : Negative x) (hy : Negative y) : Negative (x-y) := by
  intro n hn
  simp [hx n hn,hy n hn]

theorem Negative.rigid {x : Ring} (hn : Negative x) (h : LaurentPolynomial.invert x = x) :
    x = 0 := by
  ext n
  change x.coeff n = 0
  rcases le_total 0 n with he|he
  · exact hn n he
  rw [← h,LaurentPolynomial.invert_apply]
  exact hn (-n) (by omega)

variable {A : Type} [Fintype A]

/-- Columns of the bar operation on normalized standard parameters.
The coefficient of maximal length is one. -/
structure Table (A : Type) where
  rank : A → ℕ
  B : A → A → Ring
  diag : ∀ i, B i i = 1
  lower : ∀ i j, rank i ≤ rank j → i ≠ j → B i j = 0

namespace Table
variable (b : Table A)

def bar (x : A → Ring) (i : A) : Ring :=
  ∑ j, LaurentPolynomial.invert (x j) * b.B j i

theorem bar_sub (x y : A → Ring) : b.bar (x - y) = b.bar x - b.bar y := by
  ext i : 1
  simp only [bar,Pi.sub_apply,map_sub,sub_mul,Finset.sum_sub_distrib]

theorem top {x : A → Ring} {i : A}
    (h : ∀ j, x j ≠ 0 → b.rank j ≤ b.rank i) :
    b.bar x i = LaurentPolynomial.invert (x i) := by
  rw [bar,Finset.sum_eq_single i,b.diag,mul_one]
  · intro j _ hj
    by_cases e : x j = 0
    · simp [e]
    rw [b.lower _ _ (h j e) hj,mul_zero]
  simp

theorem vanishes {x : A → Ring} (h : b.bar x = x) (n : ∀ i, Negative (x i)) : x = 0 := by
  by_contra he
  have hu : (Finset.univ.filter (fun i ↦ x i ≠ 0)).Nonempty := by
    by_contra hn
    exact he (funext fun i ↦ by
      by_contra hn'
      exact hn ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn'⟩⟩)
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image _ b.rank hu
  have ht := b.top (x := x) (i := i) (fun j hj ↦ hm j (by simp [hj]))
  rw [h] at ht
  exact (Finset.mem_filter.mp hi).2 ((n i).rigid ht.symm)

def Lift (i : A) (x : A → Ring) : Prop :=
  b.bar x = x ∧ ∀ j, Negative (x j - if i = j then 1 else 0)

theorem unique {i : A} {x y : A → Ring} (hx : b.Lift i x) (hy : b.Lift i y) :
    x = y := by
  apply sub_eq_zero.mp
  refine b.vanishes (by rw [b.bar_sub,hx.1,hy.1]) (fun j ↦ ?_)
  simpa using (hx.2 j).sub (hy.2 j)

end Table

end Canonical

end BMSZ.Counting.CrossAction

import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! # The shifted square and upper triangular relations in a left ideal -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Quadratic
open Finset

theorem earlier_diagonal {n : ℕ} (μ : Fin n → ℂ) (j : Fin n) :
    (∑ i : Fin n, if i < j then μ j else 0) = (j.val : ℂ) * μ j := by
  have hfilter : (Finset.univ.filter (fun i : Fin n => i < j)) = Finset.Iio j := by
    ext i
    simp
  calc
    (∑ i : Fin n, if i < j then μ j else 0) = ∑ i ∈ Finset.univ.filter (fun i : Fin n => i < j), μ j := by
      rw [Finset.sum_filter]
    _ = ∑ i ∈ Finset.Iio j, μ j := by rw [hfilter]
    _ = (j.val : ℂ) * μ j := by rw [Finset.sum_const, Fin.card_Iio, nsmul_eq_mul]

theorem left_product {R : Type} [Ring R] [Algebra ℂ R] (I : Submodule R R) (u v : R)
    (hv : v ∈ I) :
    u * v ∈ I := by simpa using I.smul_mem u hv

theorem left_raise_lower {R : Type} [Ring R] [Algebra ℂ R] (I : Submodule R R) (x y a b : R)
    (s t : ℂ) (hx : x ∈ I) (ha : a - algebraMap ℂ R s ∈ I) (hb : b - algebraMap ℂ R t ∈ I)
    (he : x * y - y * x = a - b) :
    x * y + y * x - algebraMap ℂ R (s - t) ∈ I := by
  have hyx : y * x ∈ I := I.smul_mem y hx
  have hxy : x * y = a - b + y * x := sub_eq_iff_eq_add.mp he
  have heq : x * y + y * x - algebraMap ℂ R (s - t) = (a - algebraMap ℂ R s) - (b - algebraMap ℂ R t) + (y * x + y * x) := by
    rw [map_sub, hxy]
    abel
  rw [heq]
  exact I.add_mem (I.sub_mem ha hb) (I.add_mem hyx hyx)

end BMSZ.Theory.Paper.JAMS.Quadratic

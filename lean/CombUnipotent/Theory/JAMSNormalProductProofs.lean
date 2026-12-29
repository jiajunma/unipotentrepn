import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! # Normal ordering, the shifted bracket and the rank one relation -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal
open Finsupp

theorem normal_expansion {ι R : Type} [DecidableEq ι] [Ring R] (X D : ι → R)
    (h : ∀ j k, D j * X k = X k * D j + if j = k then 1 else 0) (i j k l : ι) :
    X i * D j * (X k * D l) = X i * X k * (D j * D l) + if j = k then X i * D l else 0 := by
  rw [← mul_assoc, mul_assoc (X i) (D j) (X k), h j k]
  by_cases hjk : j = k <;> simp [hjk, mul_assoc, mul_add, add_mul]

theorem minor_from_normal {ι R : Type} [DecidableEq ι] [Ring R] (T : ι → ι → R)
    (N : ι → ι → ι → ι → R)
    (h : ∀ i j k l, T i j * T k l = N i k j l + if j = k then T i l else 0)
    (hs : ∀ i k j l, N i k j l = N i k l j) (i j k l : ι) :
    T i j * T k l - T i l * T k j = (if j = k then T i l else 0) - (if l = k then T i j else 0) := by
  rw [h i j k l, h i l k j, hs i k j l]
  abel

theorem bracket_central_add {R : Type} [Ring R] (a b c d : R) (hc : ∀ r, c * r = r * c)
    (hd : ∀ r, d * r = r * d) :
    (a + c) * (b + d) - (b + d) * (a + c) = a * b - b * a := by
  simp only [add_mul, mul_add]
  rw [hc b, hd a, hc d]
  abel

theorem zero_shift_entries {ι R : Type} [DecidableEq ι] [Ring R] (T : ι → ι → R) (c : R)
    (i j : ι) :
    (T i j + (if i = j then c else 0)) - (if i = j then c else 0) = T i j := by
  exact add_sub_cancel_right _ _

end BMSZ.Theory.Paper.JAMS.Minimal

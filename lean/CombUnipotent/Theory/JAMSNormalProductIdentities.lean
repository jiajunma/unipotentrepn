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

theorem normal_upper_swap {ι R : Type} [DecidableEq ι] [Ring R] (X D : ι → R)
    (hx : ∀ i k, X i * X k = X k * X i) (i j k l : ι) :
    X i * X k * (D j * D l) = X k * X i * (D j * D l) := by
  rw [hx i k]

theorem bracket_from_normal {ι R : Type} [DecidableEq ι] [Ring R] (T : ι → ι → R)
    (N : ι → ι → ι → ι → R)
    (h : ∀ i j k l, T i j * T k l = N i k j l + if j = k then T i l else 0)
    (hs : ∀ i k j l, N i k j l = N i k l j) (ht : ∀ i k j l, N i k j l = N k i j l)
    (i j k l : ι) :
    T i j * T k l - T k l * T i j = (if j = k then T i l else 0) - (if l = i then T k j else 0) := by
  rw [h i j k l, h k l i j, hs i k j l, ht i k l j]
  abel

end BMSZ.Theory.Paper.JAMS.Minimal

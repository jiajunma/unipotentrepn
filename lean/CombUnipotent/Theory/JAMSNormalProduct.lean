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

theorem normal_lower_swap {ι R : Type} [DecidableEq ι] [Ring R] (X D : ι → R)
    (hd : ∀ j l, D j * D l = D l * D j) (i j k l : ι) :
    X i * X k * (D j * D l) = X i * X k * (D l * D j) := by
  rw [hd j l]

theorem trace_shift_cancels {ι R : Type} [DecidableEq ι] [Ring R] (T : ι → ι → R) (c : R)
    (i j k l : ι) :
    (if j = k then T i l + (if i = l then c else 0) else 0) - (if l = i then T k j + (if k = j then c else 0) else 0) = (if j = k then T i l else 0) - (if l = i then T k j else 0) := by
  by_cases hjk : j = k <;> by_cases hli : l = i
  · simp only [if_pos hjk, if_pos hli, if_pos hli.symm, if_pos hjk.symm]
    rw [add_sub_add_right_eq_sub]
  · have hil : i ≠ l := fun h => hli h.symm
    simp [hjk, hli, hil]
  · have hkj : k ≠ j := fun h => hjk h.symm
    simp [hjk, hli, hkj]
  · have hil : i ≠ l := fun h => hli h.symm
    have hkj : k ≠ j := fun h => hjk h.symm
    simp [hjk, hli, hil, hkj]

theorem diagonal_shift_value {V : Type} [AddCommGroup V] [Module ℂ V] (T : Module.End ℂ V)
    (v : V) (b : ℂ) (h : T v = b • v) :
    (T + (1 / 2 : ℂ) • (1 : Module.End ℂ V)) v = (b + 1 / 2) • v := by rw [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, h, add_smul]

end BMSZ.Theory.Paper.JAMS.Minimal

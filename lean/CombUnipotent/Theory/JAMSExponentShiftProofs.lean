import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! # Shift operators on the formal monomial basis -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal
open Finsupp

theorem exponent_delta {ι : Type} [DecidableEq ι] (i j : ι) :
    (Pi.single i (1 : ℂ) : ι → ℂ) j = if j = i then 1 else 0 := by
  by_cases h : j = i <;> simp [h]

theorem lower_raise {ι : Type} [DecidableEq ι] {V : Type} [AddCommGroup V] [Module ℂ V]
    (e : ι → ι → ℂ) (he : ∀ i j, e i j = if j = i then 1 else 0) (p : (ι → ℂ) → V)
    (x d : ι → Module.End ℂ V) (hx : ∀ i b, x i (p b) = p (b + e i))
    (hd : ∀ i (b : ι → ℂ), d i (p b) = b i • p (b - e i)) (i j : ι) (b : ι → ℂ) :
    d j (x i (p b)) = x i (d j (p b)) + if j = i then p b else 0 := by
  rw [hx, hd, hd, map_smul, hx, Pi.add_apply, he]
  by_cases h : j = i
  · subst j
    rw [if_pos rfl, if_pos rfl, add_sub_cancel_right, sub_add_cancel, add_smul, one_smul]
  · rw [if_neg h, if_neg h, add_zero, add_zero,
      show b + e i - e j = b - e j + e i by abel]

end BMSZ.Theory.Paper.JAMS.Minimal

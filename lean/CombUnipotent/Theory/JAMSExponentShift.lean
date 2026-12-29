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

theorem basis_apply {α : Type} {V : Type} [AddCommGroup V] [Module ℂ V] (f : α → V) (a : α) :
    Finsupp.linearCombination ℂ f (Finsupp.single a 1) = f a := by
  rw [Finsupp.linearCombination_single, one_smul]

theorem lower_commute {ι : Type} [DecidableEq ι] {V : Type} [AddCommGroup V] [Module ℂ V]
    (e : ι → ι → ℂ) (he : ∀ i j, e i j = if j = i then 1 else 0) (p : (ι → ℂ) → V)
    (d : ι → Module.End ℂ V) (hd : ∀ i (b : ι → ℂ), d i (p b) = b i • p (b - e i)) (i j : ι)
    (b : ι → ℂ) :
    d i (d j (p b)) = d j (d i (p b)) := by
  by_cases hij : i = j
  · subst j
    rfl
  · simp only [hd, map_smul, Pi.sub_apply, he, if_neg hij, if_neg (Ne.symm hij), sub_zero]
    rw [sub_right_comm b (e j) (e i), smul_comm (b j) (b i)]

theorem lower_annihilates {ι : Type} {V : Type} [AddCommGroup V] [Module ℂ V] (e : ι → ι → ℂ)
    (p : (ι → ℂ) → V) (d : ι → Module.End ℂ V)
    (hd : ∀ i (b : ι → ℂ), d i (p b) = b i • p (b - e i)) (j : ι) (b : ι → ℂ) (hz : b j = 0) :
    d j (p b) = 0 := by rw [hd j b, hz, zero_smul]

end BMSZ.Theory.Paper.JAMS.Minimal

import Mathlib.Analysis.Complex.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.LinearAlgebra.Basis.Defs

noncomputable section

namespace BMSZ.Counting.JInduction

open Module
open scoped Classical ComplexConjugate MonoidAlgebra

variable {G X Y : Type} [Group G] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] {ι : Type}

/-- A vanishing sum of squared lengths forces the coefficient at one to vanish. -/
theorem column_zero_pairing [Fintype G] (B : G → ℂ) (h : (∑ g, B g * conj (B g)) = 0) : B 1 = 0 := by
  have hre := congrArg Complex.re h
  simp only [Complex.mul_conj, Complex.re_sum, Complex.ofReal_re, Complex.zero_re] at hre
  have hall := (Finset.sum_eq_zero_iff_of_nonneg
    (fun g _ => Complex.normSq_nonneg (B g))).mp hre
  exact Complex.normSq_eq_zero.mp (hall 1 (Finset.mem_univ 1))

end BMSZ.Counting.JInduction

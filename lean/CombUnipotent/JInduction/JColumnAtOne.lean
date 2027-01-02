import Mathlib.Analysis.Complex.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.LinearAlgebra.Basis.Defs
import CombUnipotent.JInduction.JColumnPositive
import CombUnipotent.JInduction.JColumnPairing

noncomputable section

namespace BMSZ.Counting.JInduction

open Module
open scoped Classical ComplexConjugate MonoidAlgebra

variable {G X Y : Type} [Group G] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] {ι : Type}

/-- A coefficient in the image and the adjoint kernel vanishes at one. -/
theorem column_adjoint_at_one [Fintype G] (a : G → ℂ) (ha : ∀ g, conj (a g) = a g) (F B : G → ℂ) (h : ∀ t, (∑ g, a g * F (t*g)) = B t) (hz : ∀ t, (∑ g, a g * B (t*g⁻¹)) = 0) : B 1 = 0 := by
  apply column_zero_pairing B
  have hpair := column_sum_pairing a ha F B
  simpa only [h, hz, map_zero, mul_zero, Finset.sum_const_zero] using hpair

end BMSZ.Counting.JInduction

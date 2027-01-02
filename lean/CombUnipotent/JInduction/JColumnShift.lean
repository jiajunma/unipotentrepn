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

/-- Right translation in one summand moves to the inverse in the other. -/
theorem column_sum_shift [Fintype G] (a : G → ℂ) (ha : ∀ g, conj (a g) = a g) (F B : G → ℂ) (g : G) :
    (∑ h, a g * F (h * g) * conj (B h)) = ∑ h, F h * conj (a g * B (h * g⁻¹)) := by
  refine Fintype.sum_equiv (Equiv.mulRight g) _ _ ?_
  intro h
  change a g * F (h * g) * conj (B h) =
    F (h * g) * conj (a g * B ((h * g) * g⁻¹))
  rw [mul_inv_cancel_right, map_mul, ha g]
  ring

end BMSZ.Counting.JInduction

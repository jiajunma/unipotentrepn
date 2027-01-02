import Mathlib.Analysis.Complex.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.LinearAlgebra.Basis.Defs
import CombUnipotent.JInduction.JColumnShift

noncomputable section

namespace BMSZ.Counting.JInduction

open Module
open scoped Classical ComplexConjugate MonoidAlgebra

variable {G X Y : Type} [Group G] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] {ι : Type}

/-- Matrix coefficients satisfy the finite adjoint identity. -/
theorem column_sum_pairing [Fintype G] (a : G → ℂ) (ha : ∀ g, conj (a g) = a g) (F B : G → ℂ) :
    (∑ h, (∑ g, a g * F (h * g)) * conj (B h)) =
      ∑ h, F h * conj (∑ g, a g * B (h * g⁻¹)) := by
  simp only [Finset.sum_mul, map_sum, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g hg
  exact column_sum_shift a ha F B g

end BMSZ.Counting.JInduction

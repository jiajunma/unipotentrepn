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

/-- Transposing the inverse and evaluating recovers the original constituent. -/
theorem column_right_bidual [FiniteDimensional ℂ X] (U : Representation ℂ G X) (S : Representation ℂ G Y) (p : Representation.Equiv U.dual S) : Nonempty (Representation.Equiv U S.dual) := by
  refine ⟨(Representation.Equiv.mk ((Module.evalEquiv ℂ X).trans p.symm.toLinearEquiv.dualMap) ?_ :
    Representation.Equiv U S.dual)⟩
  intro g
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  have h : p.symm (S g⁻¹ y) x = p.symm y (U (g⁻¹)⁻¹ x) := by
    exact congrArg (fun f : Module.Dual ℂ X => f x)
      (Representation.IntertwiningMap.isIntertwining S U.dual p.symm.toIntertwiningMap g⁻¹ y)
  rw [inv_inv] at h
  exact h.symm

end BMSZ.Counting.JInduction

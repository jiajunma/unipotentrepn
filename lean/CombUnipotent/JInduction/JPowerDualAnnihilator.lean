import CombUnipotent.Annihilator.CorootComparison
import CombUnipotent.Annihilator.CartanPolynomial
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RepresentationTheory.Character
import CombUnipotent.JInduction.JPowerDualEvaluation
import CombUnipotent.JInduction.JPowerDualModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Flag.Roots

open Module
open scoped Classical

variable {D : LieData} {B : Flag D} {X : Type} [AddCommGroup X] [Module ℂ X]

/-- The inverse image of the power space has zero annihilator. -/
theorem symmetric_dual_annihilator (K : D.InvariantForm) (d : ℕ) (B : Flag D) : ((Powers.space (E := B.h) ⊤ d).comap (symmetricFunctional K d)).dualCoannihilator = ⊥ := by
  have := Powers.finite (E := B.h) ⊤ d
  rw [eq_bot_iff]
  intro p hp
  rw [Submodule.mem_bot]
  apply Subtype.ext
  funext x
  exact (Submodule.mem_dualCoannihilator p).mp hp (symmetricEvaluation d x) (by
    rw [Submodule.mem_comap, symmetric_dual_evaluation]
    exact (symmetricKernel K d x).property)

end BMSZ.Counting.Continuation.AV.Flag.Roots

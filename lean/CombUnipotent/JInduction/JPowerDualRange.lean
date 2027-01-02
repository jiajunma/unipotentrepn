import CombUnipotent.Annihilator.CorootComparison
import CombUnipotent.Annihilator.CartanPolynomial
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RepresentationTheory.Character
import CombUnipotent.JInduction.JPowerDualAnnihilator
import CombUnipotent.JInduction.JPowerDualModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Flag.Roots

open Module
open scoped Classical

variable {D : LieData} {B : Flag D} {X : Type} [AddCommGroup X] [Module ℂ X]

/-- Every transformed functional belongs to the actual polynomial space. -/
theorem symmetric_dual_range (K : D.InvariantForm) (d : ℕ) (f : Dual ℂ ↥(Powers.space (E := B.h) ⊤ d)) : symmetricFunctional K d f ∈ Powers.space (E := B.h) ⊤ d := by
  have := Powers.finite (E := B.h) ⊤ d
  let N := (Powers.space (E := B.h) ⊤ d).comap (symmetricFunctional K d)
  have e : N.dualCoannihilator.dualAnnihilator = N :=
    Subspace.dualCoannihilator_dualAnnihilator_eq
  have h : N.dualCoannihilator = ⊥ := symmetric_dual_annihilator K d B
  rw [h, Submodule.dualAnnihilator_bot] at e
  change f ∈ N
  rw [← e]
  exact Submodule.mem_top

end BMSZ.Counting.Continuation.AV.Flag.Roots

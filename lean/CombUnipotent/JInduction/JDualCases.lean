import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.Dual.Lemmas
import CombUnipotent.JInduction.Passage
import CombUnipotent.JInduction.JDualStable
import CombUnipotent.JInduction.JDualAnnihilator

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G X Y : Type} [Group G] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y]

/-- An invariant subspace of the contragredient is zero or full. -/
theorem right_dual_cases [FiniteDimensional ℂ X] (U : Representation ℂ G X) (hU : U.IsIrreducible)
    (W : Subrepresentation U.dual) : W = ⊥ ∨ W = ⊤ := by
  rcases right_dual_stable U hU W.toSubmodule.dualCoannihilator (right_dual_annihilator U W) with h | h
  · have he : W.toSubmodule.dualCoannihilator.dualAnnihilator = W.toSubmodule :=
      Subspace.dualCoannihilator_dualAnnihilator_eq
    rw [h, Submodule.dualAnnihilator_bot] at he
    right
    exact Subrepresentation.toSubmodule_injective he.symm
  · have he : W.toSubmodule.dualCoannihilator.dualAnnihilator = W.toSubmodule :=
      Subspace.dualCoannihilator_dualAnnihilator_eq
    rw [h, Submodule.dualAnnihilator_top] at he
    left
    exact Subrepresentation.toSubmodule_injective he.symm

end BMSZ.Counting.JInduction

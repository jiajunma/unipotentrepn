import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.Dual.Lemmas
import CombUnipotent.JInduction.Passage
import CombUnipotent.JInduction.JDualVector
import CombUnipotent.JInduction.JDualCases
import CombUnipotent.JInduction.JGenerateOrder

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G X Y : Type} [Group G] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y]

/-- The contragredient of a finite dimensional simple complex representation is simple. -/
theorem right_dual_simple [FiniteDimensional ℂ X] (U : Representation ℂ G X) (hU : U.IsIrreducible) : U.dual.IsIrreducible := by
  obtain ⟨x, hx⟩ := right_dual_vector U hU
  letI : Nontrivial X := ⟨⟨x, 0, hx⟩⟩
  letI : Nontrivial (Subrepresentation U.dual) :=
    subrep_nontrivial_order U.dual (exists_ne (0 : Module.Dual ℂ X))
  constructor
  intro W
  exact right_dual_cases U hU W

end BMSZ.Counting.JInduction

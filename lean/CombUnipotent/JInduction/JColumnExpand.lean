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

/-- Expand the action of the singleton sum on a vector. -/
theorem column_action_expansion [Fintype G] (a : G → ℂ) (P : Representation ℂ G X) (x : X) :
    P.asAlgebraHom (∑ g, a g • MonoidAlgebra.single g (1 : ℂ)) x =
      ∑ g, a g • P g x := by
  simp only [map_sum, map_smul, Representation.asAlgebraHom_single_one, LinearMap.sum_apply, LinearMap.smul_apply]

end BMSZ.Counting.JInduction

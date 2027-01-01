import CombUnipotent.JInduction.JMatrixAction
import CombUnipotent.JInduction.JMatrixLeft
import CombUnipotent.JInduction.JMatrixRight
import CombUnipotent.JInduction.JMatrixCoeff
import CombUnipotent.JInduction.JMatrixSum
import CombUnipotent.JInduction.JMatrixRankTrace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Tactic.Ring

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G H ι U V Z : Type} [Group G] [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The span of the individual left translates of a specified element. -/
def leftColumnSpan (c : MonoidAlgebra ℂ G) : Submodule ℂ (MonoidAlgebra ℂ G) :=
  Submodule.span ℂ (Set.range (fun g : G => MonoidAlgebra.single g (1 : ℂ) * c))

/-- A column with the specified complex linear row in the ambient matrix block. -/
def rowLift [Fintype G] [FiniteDimensional ℂ Z] (S : Representation ℂ G Z)
    (p : Z →ₗ[ℂ] ℂ) (w : Z) : MonoidAlgebra ℂ G :=
  matrixLift S (p.smulRight w)

end BMSZ.Counting.JInduction

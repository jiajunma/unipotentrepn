import CombUnipotent.JInduction.JRowSandwich
import CombUnipotent.JInduction.JRowActProduct
import CombUnipotent.JInduction.JMatrixAction
import CombUnipotent.Annihilator.Powers

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module BMSZ.Counting.Continuation.AV
open scoped Classical MonoidAlgebra

variable {G ι U V Z E X : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup E] [Module ℂ E]
  [AddCommGroup X] [Module ℂ X]

/-- The element obtained from the identity endomorphism of the simple constituent. -/
def centralColumn [Fintype G] [FiniteDimensional ℂ Z] (S : Representation ℂ G Z) :
    MonoidAlgebra ℂ G :=
  matrixLift S 1

end BMSZ.Counting.JInduction

import CombUnipotent.JInduction.JCentralLeft
import CombUnipotent.JInduction.JCentralRight
import CombUnipotent.JInduction.JCentralModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module BMSZ.Counting.Continuation.AV
open scoped Classical MonoidAlgebra

variable {G ι U V Z E X : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup E] [Module ℂ E]
  [AddCommGroup X] [Module ℂ X]

/-- The identity column commutes with the entire group algebra. -/
theorem central_column_commute [Fintype G] [FiniteDimensional ℂ Z] (S : Representation ℂ G Z) (r : MonoidAlgebra ℂ G) : centralColumn S * r = r * centralColumn S := by
  exact (central_column_mul S r).trans (mul_central_column S r).symm

end BMSZ.Counting.JInduction

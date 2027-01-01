import CombUnipotent.JInduction.JRowSmul
import CombUnipotent.JInduction.JRowModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G H ι U V Z : Type} [Group G] [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Homogeneity in the column vector. -/
theorem row_lift_smul [Fintype G] [FiniteDimensional ℂ Z]
    (S : Representation ℂ G Z) (p : Z →ₗ[ℂ] ℂ) (w : Z) (r : ℂ) :
    rowLift S p (r • w) = r • rowLift S p w := by
  change matrixLift S (p.smulRight (r • w)) = r • matrixLift S (p.smulRight w)
  rw [show p.smulRight (r • w) = r • p.smulRight w by
    apply LinearMap.ext
    intro x
    change p x • (r • w) = r • (p x • w)
    exact smul_comm (p x) r w]
  exact matrix_lift_smul S (p.smulRight w) r

end BMSZ.Counting.JInduction

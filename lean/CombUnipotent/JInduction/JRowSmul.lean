import CombUnipotent.JInduction.JRowModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G H ι U V Z : Type} [Group G] [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Complex homogeneity of the normalized matrix lift. -/
theorem matrix_lift_smul [Fintype G] [FiniteDimensional ℂ Z]
    (S : Representation ℂ G Z) (A : Module.End ℂ Z) (r : ℂ) :
    matrixLift S (r • A) = r • matrixLift S A := by
  ext g
  calc
    (matrixLift S (r • A)).coeff g = r • (matrixLift S A).coeff g := by
      simp only [matrix_lift_coeff, LinearMap.comp_smul, map_smul, smul_eq_mul]
      ring
    _ = (r • matrixLift S A).coeff g := by simp

end BMSZ.Counting.JInduction

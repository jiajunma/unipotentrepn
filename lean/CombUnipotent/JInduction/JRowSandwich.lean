import CombUnipotent.JInduction.JRowAdd
import CombUnipotent.JInduction.JRowSmul
import CombUnipotent.JInduction.JRowModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G H ι U V Z : Type} [Group G] [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The normalized matrix lift respects both group algebra actions simultaneously. -/
theorem matrix_lift_bimodule [Fintype G] [FiniteDimensional ℂ Z] (S : Representation ℂ G Z) (A : Module.End ℂ Z) (a b : MonoidAlgebra ℂ G) : a * matrixLift S A * b = matrixLift S (S.asAlgebraHom a * A * S.asAlgebraHom b) := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
      induction b using MonoidAlgebra.induction_on with
      | of h =>
          change MonoidAlgebra.single g (1 : ℂ) * matrixLift S A * MonoidAlgebra.single h (1 : ℂ) =
            matrixLift S (S.asAlgebraHom (MonoidAlgebra.single g (1 : ℂ)) * A *
              S.asAlgebraHom (MonoidAlgebra.single h (1 : ℂ)))
          first
          | ((rw [← matrix_lift_left, ← matrix_lift_right] <;> (try simp only [Representation.asAlgebraHom_single_one, one_smul])) <;> try rfl) <;> done
          | ((rw [matrix_lift_left, matrix_lift_right] <;> (try simp only [Representation.asAlgebraHom_single_one, one_smul])) <;> try rfl) <;> done
          | ((rw [matrix_lift_left, ← matrix_lift_right] <;> (try simp only [Representation.asAlgebraHom_single_one, one_smul])) <;> try rfl) <;> done
          | ((rw [← matrix_lift_left, matrix_lift_right] <;> (try simp only [Representation.asAlgebraHom_single_one, one_smul])) <;> try rfl) <;> done
      | add u v hu hv =>
          simp only [map_add, add_mul, mul_add, matrix_lift_add, hu, hv]
      | smul r u hu =>
          simp only [map_smul, smul_mul_assoc, mul_smul_comm, matrix_lift_smul, hu]
  | add u v hu hv =>
      simp only [map_add, add_mul, mul_add, matrix_lift_add, hu, hv]
  | smul r u hu =>
      simp only [map_smul, smul_mul_assoc, mul_smul_comm, matrix_lift_smul, hu]

end BMSZ.Counting.JInduction

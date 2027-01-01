import CombUnipotent.JInduction.JQuotModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι U V Z A B : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B]

/-- The explicit column section is homogeneous. -/
theorem supported_column_smul [Fintype G] [FiniteDimensional ℂ Z] (S : Representation ℂ G Z) (i : Z →ₗ[ℂ] V) (q : V →ₗ[ℂ] U) (T : U →ₗ[ℂ] Z) (a : ℂ) :
    supportedColumn S i q (a • T) = a • supportedColumn S i q T := by
  unfold supportedColumn
  have h : (a • T).comp (q.comp i) = a • (T.comp (q.comp i)) := by
    ext z
    simp only [LinearMap.comp_apply, LinearMap.smul_apply]
  rw [h, matrix_lift_smul]

end BMSZ.Counting.JInduction

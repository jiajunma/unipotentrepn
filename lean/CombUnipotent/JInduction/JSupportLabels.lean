import CombUnipotent.JInduction.JSupportAll
import CombUnipotent.JInduction.JSupportNeed
import CombUnipotent.JInduction.JSupportEnough
import CombUnipotent.JInduction.JSupportModel
import CombUnipotent.JInduction.JRowModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι I U V Z W : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup W] [Module ℂ W]

/-- All lifted columns have support exactly when the labels cover the basis. -/
theorem matrix_lift_labels_iff [Fintype G] [FiniteDimensional ℂ Z] [Fintype ι] (S : Representation ℂ G Z) (hS : S.IsIrreducible) (c : ι → MonoidAlgebra ℂ G) (b : Z →ₗ[ℂ] U) (e : Basis I ℂ U) (l : ι → I) (v : ι → Z) (hv : ∀ j, v j ≠ 0) (ha : ∀ j z, S.asAlgebraHom (c j) z = (e.repr (b z) (l j)) • v j) (a : U →ₗ[ℂ] Z) (hs : b.comp a = LinearMap.id) : (∀ T : U →ₗ[ℂ] Z, matrixLift S (T.comp b) ∈ (⨆ j : ι, leftColumnSpan (c j))) ↔ Function.Surjective l := by
  rw [matrix_lift_all_support_iff S hS c b]
  constructor
  · intro h
    exact column_labels_necessary S c b e l v ha a hs h
  · intro h
    exact column_all_labels_suffice S c b e l v hv ha h

end BMSZ.Counting.JInduction

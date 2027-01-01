import CombUnipotent.JInduction.JSupportLabels
import CombUnipotent.JInduction.JSupportModel
import CombUnipotent.JInduction.JRowModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι I U V Z W : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup W] [Module ℂ W]

/-- Every supporting list has at least as many entries as there are labels. -/
theorem matrix_lift_label_minimum [Fintype I] [Fintype G] [FiniteDimensional ℂ Z] [Fintype ι] (S : Representation ℂ G Z) (hS : S.IsIrreducible) (c : ι → MonoidAlgebra ℂ G) (b : Z →ₗ[ℂ] U) (e : Basis I ℂ U) (l : ι → I) (v : ι → Z) (hv : ∀ j, v j ≠ 0) (ha : ∀ j z, S.asAlgebraHom (c j) z = (e.repr (b z) (l j)) • v j) (a : U →ₗ[ℂ] Z) (hs : b.comp a = LinearMap.id) (hm : (∀ T : U →ₗ[ℂ] Z, matrixLift S (T.comp b) ∈ (⨆ j : ι, leftColumnSpan (c j)))) : Fintype.card I ≤ Fintype.card ι := by
  apply Fintype.card_le_of_surjective l
  exact (matrix_lift_labels_iff S hS c b e l v hv ha a hs).mp hm

end BMSZ.Counting.JInduction

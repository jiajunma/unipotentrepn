import CombUnipotent.JInduction.JSupportRead
import CombUnipotent.JInduction.JSupportModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι I U V Z W : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup W] [Module ℂ W]

/-- Every basis coordinate occurring forces common vanishing. -/
theorem column_all_labels_suffice (S : Representation ℂ G Z) (c : ι → MonoidAlgebra ℂ G) (b : Z →ₗ[ℂ] U) (e : Basis I ℂ U) (l : ι → I) (v : ι → Z) (hv : ∀ j, v j ≠ 0) (ha : ∀ j z, S.asAlgebraHom (c j) z = (e.repr (b z) (l j)) • v j) (hl : Function.Surjective l) : ∀ z : Z, (∀ j, S.asAlgebraHom (c j) z = 0) → b z = 0 := by
  intro z hz
  apply e.ext_elem
  intro d
  obtain ⟨j, rfl⟩ := hl d
  have hcoord : e.repr (b z) (l j) = 0 :=
    (column_label_zero S c b e l v hv ha z j).mp (hz j)
  simpa only [map_zero, Finsupp.zero_apply] using hcoord

end BMSZ.Counting.JInduction

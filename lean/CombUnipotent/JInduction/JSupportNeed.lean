import CombUnipotent.JInduction.JSupportObstruction
import CombUnipotent.JInduction.JSupportModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι I U V Z W : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup W] [Module ℂ W]

/-- Universal vanishing requires every index of the split basis. -/
theorem column_labels_necessary
    (S : Representation ℂ G Z) (c : ι → MonoidAlgebra ℂ G) (b : Z →ₗ[ℂ] U)
    (e : Basis I ℂ U) (l : ι → I) (v : ι → Z)
    (ha : ∀ j z, S.asAlgebraHom (c j) z = (e.repr (b z) (l j)) • v j)
    (a : U →ₗ[ℂ] Z) (hs : b.comp a = LinearMap.id)
    (hk : ∀ z : Z, (∀ j, S.asAlgebraHom (c j) z = 0) → b z = 0) :
    Function.Surjective l := by
  intro d
  by_contra h
  have hm : ∀ j, l j ≠ d := fun j hj => h ⟨j, hj⟩
  obtain ⟨z, hz, hzb⟩ := column_missing_label_obstruction S c b e l v ha a hs d hm
  exact hzb (hk z hz)

end BMSZ.Counting.JInduction

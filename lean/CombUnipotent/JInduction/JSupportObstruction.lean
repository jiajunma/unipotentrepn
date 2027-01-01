import CombUnipotent.JInduction.JSupportMiss
import CombUnipotent.JInduction.JSupportLift
import CombUnipotent.JInduction.JSupportModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι I U V Z W : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup W] [Module ℂ W]

/-- Failure of coverage supplies a common vector with nonzero row image. -/
theorem column_missing_label_obstruction (S : Representation ℂ G Z) (c : ι → MonoidAlgebra ℂ G) (b : Z →ₗ[ℂ] U) (e : Basis I ℂ U) (l : ι → I) (v : ι → Z) (ha : ∀ j z, S.asAlgebraHom (c j) z = (e.repr (b z) (l j)) • v j) (a : U →ₗ[ℂ] Z) (hs : b.comp a = LinearMap.id) (d : I) (hm : ∀ j, l j ≠ d) : ∃ z : Z, (∀ j, S.asAlgebraHom (c j) z = 0) ∧ b z ≠ 0 := by
  refine ⟨a (e d), column_missing_label S c b e l v ha a hs d hm, ?_⟩
  rw [column_basis_section b e a hs d]
  exact e.ne_zero d

end BMSZ.Counting.JInduction

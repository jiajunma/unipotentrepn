import CombUnipotent.JInduction.JSupportLift
import CombUnipotent.JInduction.JSupportModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι I U V Z W : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup W] [Module ℂ W]

/-- The lift of an omitted basis vector is killed by every listed action. -/
theorem column_missing_label (S : Representation ℂ G Z) (c : ι → MonoidAlgebra ℂ G) (b : Z →ₗ[ℂ] U) (e : Basis I ℂ U) (l : ι → I) (v : ι → Z) (ha : ∀ j z, S.asAlgebraHom (c j) z = (e.repr (b z) (l j)) • v j) (a : U →ₗ[ℂ] Z) (hs : b.comp a = LinearMap.id) (d : I) (hm : ∀ j, l j ≠ d) : ∀ j, S.asAlgebraHom (c j) (a (e d)) = 0 := by
  classical
  intro j
  rw [ha j, column_basis_section b e a hs d, e.repr_self_apply d (l j), if_neg (Ne.symm (hm j)), zero_smul]

end BMSZ.Counting.JInduction

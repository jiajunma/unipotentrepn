import CombUnipotent.JInduction.JSupportModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι I U V Z W : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup W] [Module ℂ W]

/-- An action with a nonzero column detects its specified coordinate. -/
theorem column_label_zero (S : Representation ℂ G Z) (c : ι → MonoidAlgebra ℂ G) (b : Z →ₗ[ℂ] U) (e : Basis I ℂ U) (l : ι → I) (v : ι → Z) (hv : ∀ j, v j ≠ 0) (ha : ∀ j z, S.asAlgebraHom (c j) z = (e.repr (b z) (l j)) • v j) (z : Z) (j : ι) : S.asAlgebraHom (c j) z = 0 ↔ e.repr (b z) (l j) = 0 := by
  simp only [ha j z, smul_eq_zero, hv j, or_false]

end BMSZ.Counting.JInduction

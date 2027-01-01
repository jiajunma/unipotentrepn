import CombUnipotent.JInduction.JSupportModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι I U V Z W : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup W] [Module ℂ W]

/-- The lifted vector has the indicated basis coordinate. -/
theorem column_basis_section (b : Z →ₗ[ℂ] U) (e : Basis I ℂ U) (a : U →ₗ[ℂ] Z) (hs : b.comp a = LinearMap.id) (d : I) : b (a (e d)) = e d := by
  have h := LinearMap.congr_fun hs (e d)
  simpa only [LinearMap.comp_apply, LinearMap.id_apply] using h

end BMSZ.Counting.JInduction

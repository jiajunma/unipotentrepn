import CombUnipotent.JInduction.JRowVectors
import CombUnipotent.JInduction.JRowModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G H ι U V Z : Type} [Group G] [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The endomorphism of the included space as a sum of rows. -/
theorem column_endomorphism_sum [Fintype ι] (q : V →ₗ[ℂ] U) (m : ι → V →ₗ[ℂ] ℂ) (u : ι → U) (hq : ∀ z, q z = ∑ j : ι, m j z • u j) (T : U →ₗ[ℂ] Z) (S : Representation ℂ G Z) (P : Representation ℂ G V) (i : S.IntertwiningMap P) : T.comp (q.comp i.toLinearMap) = ∑ j : ι, ((m j).comp i.toLinearMap).smulRight (T (u j)) := by
  ext w
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smulRight_apply]
  exact column_factor_sum q m u hq T (i w)

end BMSZ.Counting.JInduction

import CombUnipotent.JInduction.JRowEach
import CombUnipotent.JInduction.JRowModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G H ι U V Z : Type} [Group G] [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Membership in the sum of the prescribed left spans. -/
theorem row_lift_sum_mem [Fintype ι] [Fintype G] [FiniteDimensional ℂ Z] (S : Representation ℂ G Z) (hS : S.IsIrreducible) (P : Representation ℂ G V) (i : S.IntertwiningMap P) (hi : Function.Injective i) (c : ι → MonoidAlgebra ℂ G) (m : ι → V →ₗ[ℂ] ℂ) (v : ι → Z) (u : ι → U) (hn : ∀ j, v j ≠ 0) (ha : ∀ j z, P.asAlgebraHom (c j) z = m j z • i (v j)) (T : U →ₗ[ℂ] Z) : (∑ j : ι, rowLift S ((m j).comp i.toLinearMap) (T (u j))) ∈ ⨆ j : ι, leftColumnSpan (c j) := by
  apply Submodule.sum_mem
  intro j hj
  exact (le_iSup (fun k => leftColumnSpan (c k)) j)
    ((row_lift_each S hS P i hi c m v u hn ha T j).1)

end BMSZ.Counting.JInduction

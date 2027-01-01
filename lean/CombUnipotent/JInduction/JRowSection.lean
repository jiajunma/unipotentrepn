import CombUnipotent.JInduction.JRowSum
import CombUnipotent.JInduction.JRowEach
import CombUnipotent.JInduction.JRowContains
import CombUnipotent.JInduction.JRowAll
import CombUnipotent.JInduction.JRowModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G H ι U V Z : Type} [Group G] [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- An intrinsic matrix section supported in the original left spans. -/
theorem supported_matrix_section [Fintype ι] [Fintype G] [FiniteDimensional ℂ Z] (S : Representation ℂ G Z) (hS : S.IsIrreducible) (P : Representation ℂ G V) (i : S.IntertwiningMap P) (hi : Function.Injective i) (c : ι → MonoidAlgebra ℂ G) (m : ι → V →ₗ[ℂ] ℂ) (v : ι → Z) (u : ι → U) (hn : ∀ j, v j ≠ 0) (ha : ∀ j z, P.asAlgebraHom (c j) z = m j z • i (v j)) (T : U →ₗ[ℂ] Z) (q : V →ₗ[ℂ] U) (hq : ∀ z, q z = ∑ j : ι, m j z • u j) : matrixLift S (T.comp (q.comp i.toLinearMap)) = (∑ j : ι, rowLift S ((m j).comp i.toLinearMap) (T (u j))) ∧ (∀ j, rowLift S ((m j).comp i.toLinearMap) (T (u j)) ∈ leftColumnSpan (c j)) ∧ matrixLift S (T.comp (q.comp i.toLinearMap)) ∈ (⨆ j : ι, leftColumnSpan (c j)) ∧ (∀ z : V, P.asAlgebraHom (matrixLift S (T.comp (q.comp i.toLinearMap))) z = i (T (q z))) := by
  have hfactor := row_lift_factor_sum q m u hq T S P i
  refine ⟨hfactor, ?_, ?_, ?_⟩
  · intro j
    exact (row_lift_each S hS P i hi c m v u hn ha T j).1
  · rw [hfactor]
    exact row_lift_sum_mem S hS P i hi c m v u hn ha T
  · intro z
    rw [hfactor]
    exact row_lift_sum_action S hS P i hi c m v u hn ha T q hq z

end BMSZ.Counting.JInduction

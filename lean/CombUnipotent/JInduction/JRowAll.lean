import CombUnipotent.JInduction.JRowEach
import CombUnipotent.JInduction.JRowVectors
import CombUnipotent.JInduction.JRowModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G H ι U V Z : Type} [Group G] [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Action of the finite sum on every ambient vector. -/
theorem row_lift_sum_action [Fintype ι] [Fintype G] [FiniteDimensional ℂ Z] (S : Representation ℂ G Z) (hS : S.IsIrreducible) (P : Representation ℂ G V) (i : S.IntertwiningMap P) (hi : Function.Injective i) (c : ι → MonoidAlgebra ℂ G) (m : ι → V →ₗ[ℂ] ℂ) (v : ι → Z) (u : ι → U) (hn : ∀ j, v j ≠ 0) (ha : ∀ j z, P.asAlgebraHom (c j) z = m j z • i (v j)) (T : U →ₗ[ℂ] Z) (q : V →ₗ[ℂ] U) (hq : ∀ z, q z = ∑ j : ι, m j z • u j) (z : V) : P.asAlgebraHom (∑ j : ι, rowLift S ((m j).comp i.toLinearMap) (T (u j))) z = i (T (q z)) := by
  rw [map_sum, LinearMap.sum_apply]
  rw [column_factor_sum q m u hq T z, map_sum]
  simp_rw [map_smul]
  apply Finset.sum_congr rfl
  intro j hj
  exact (row_lift_each S hS P i hi c m v u hn ha T j).2 z

end BMSZ.Counting.JInduction

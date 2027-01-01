import CombUnipotent.JInduction.JRowOne
import CombUnipotent.JInduction.JRowModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G H ι U V Z : Type} [Group G] [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Each summand stays in the prescribed left span and has its full ambient action. -/
theorem row_lift_each [Fintype ι] [Fintype G] [FiniteDimensional ℂ Z] (S : Representation ℂ G Z) (hS : S.IsIrreducible) (P : Representation ℂ G V) (i : S.IntertwiningMap P) (hi : Function.Injective i) (c : ι → MonoidAlgebra ℂ G) (m : ι → V →ₗ[ℂ] ℂ) (v : ι → Z) (u : ι → U) (hn : ∀ j, v j ≠ 0) (ha : ∀ j z, P.asAlgebraHom (c j) z = m j z • i (v j)) (T : U →ₗ[ℂ] Z) (j : ι) : rowLift S ((m j).comp i.toLinearMap) (T (u j)) ∈ leftColumnSpan (c j) ∧ ∀ z : V, P.asAlgebraHom (rowLift S ((m j).comp i.toLinearMap) (T (u j))) z = m j z • i (T (u j)) := by
  exact row_lift_supported_ambient S hS P i hi (c j) (m j) (v j) (T (u j)) (hn j) (ha j)

end BMSZ.Counting.JInduction

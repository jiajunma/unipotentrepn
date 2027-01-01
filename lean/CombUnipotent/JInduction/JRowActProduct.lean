import Mathlib.RepresentationTheory.Intertwining
import CombUnipotent.JInduction.JRowRecover
import CombUnipotent.JInduction.JRowModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G H ι U V Z : Type} [Group G] [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Act by the translating element after the original rank-one element. -/
theorem column_product_on_ambient [Fintype G] [FiniteDimensional ℂ Z] (S : Representation ℂ G Z) (hS : S.IsIrreducible) (P : Representation ℂ G V) (i : S.IntertwiningMap P) (c : MonoidAlgebra ℂ G) (m : V →ₗ[ℂ] ℂ) (l : Z →ₗ[ℂ] ℂ) (v : Z) (w : Z) (hl : l v = 1) (hm : ∀ z : V, P.asAlgebraHom c z = m z • i v) (z : V) : P.asAlgebraHom (rowLift S l w * c) z = m z • i w := by
  have hi : P.asAlgebraHom (rowLift S l w) (i v) =
      i (S.asAlgebraHom (rowLift S l w) v) := by
    exact ((Representation.IntertwiningMap.equivLinearMapAsModule S P i).map_smul
      (rowLift S l w) (S.asModuleEquiv.symm v)).symm
  calc
    P.asAlgebraHom (rowLift S l w * c) z =
        P.asAlgebraHom (rowLift S l w) (P.asAlgebraHom c z) := by
      rw [map_mul, Module.End.mul_apply]
    _ = P.asAlgebraHom (rowLift S l w) (m z • i v) := by rw [hm z]
    _ = m z • P.asAlgebraHom (rowLift S l w) (i v) := by rw [map_smul]
    _ = m z • i (S.asAlgebraHom (rowLift S l w) v) := by rw [hi]
    _ = m z • i w := by rw [normalized_row_recovers S hS l v w hl]

end BMSZ.Counting.JInduction

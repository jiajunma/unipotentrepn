import CombUnipotent.JInduction.JRowPair
import CombUnipotent.JInduction.JRowSandwich
import CombUnipotent.JInduction.JRowModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G H ι U V Z : Type} [Group G] [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The individual principal left multiple, independent of auxiliary choices. -/
theorem row_lift_product [Fintype G] [FiniteDimensional ℂ Z] (S : Representation ℂ G Z) (c : MonoidAlgebra ℂ G) (p : Z →ₗ[ℂ] ℂ) (l : Z →ₗ[ℂ] ℂ) (v : Z) (w : Z) (hl : l v = 1) (hc : S.asAlgebraHom c = p.smulRight v) : rowLift S l w * c = rowLift S p w := by
  unfold rowLift
  simpa only [one_mul, map_one, hc, Module.End.mul_eq_comp,
    row_pair_product p l v w hl] using
    (matrix_lift_bimodule S (l.smulRight w) 1 c)

end BMSZ.Counting.JInduction

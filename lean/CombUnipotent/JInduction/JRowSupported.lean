import CombUnipotent.JInduction.JRowNormalized
import CombUnipotent.JInduction.JRowProduct
import CombUnipotent.JInduction.JRowRange
import CombUnipotent.JInduction.JRowModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G H ι U V Z : Type} [Group G] [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Support in the span of one specified basal element. -/
theorem row_lift_mem_left_span [Fintype G] [FiniteDimensional ℂ Z] (S : Representation ℂ G Z) (c : MonoidAlgebra ℂ G) (p : Z →ₗ[ℂ] ℂ) (v : Z) (w : Z) (hv : v ≠ 0) (hc : S.asAlgebraHom c = p.smulRight v) : rowLift S p w ∈ leftColumnSpan c := by
  obtain ⟨l, hl⟩ := dual_row_normalization v hv
  rw [left_column_span_eq_range]
  refine ⟨rowLift S l w, ?_⟩
  change rowLift S l w * c = rowLift S p w
  exact row_lift_product S c p l v w hl hc

end BMSZ.Counting.JInduction

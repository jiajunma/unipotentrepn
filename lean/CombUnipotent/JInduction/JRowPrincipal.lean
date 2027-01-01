import CombUnipotent.JInduction.JRowSupported
import CombUnipotent.JInduction.JRowNormalized
import CombUnipotent.JInduction.JRowRecover
import CombUnipotent.JInduction.JRowProduct
import CombUnipotent.JInduction.JRowModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G H ι U V Z : Type} [Group G] [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- A translating element in the selected principal left span. -/
theorem principal_column_lift [Fintype G] [FiniteDimensional ℂ Z] (S : Representation ℂ G Z) (hS : S.IsIrreducible) (c : MonoidAlgebra ℂ G) (p : Z →ₗ[ℂ] ℂ) (v : Z) (w : Z) (hv : v ≠ 0) (hc : S.asAlgebraHom c = p.smulRight v) : rowLift S p w ∈ leftColumnSpan c ∧ ∃ l : Z →ₗ[ℂ] ℂ, l v = 1 ∧ S.asAlgebraHom (rowLift S l w) v = w ∧ rowLift S l w * c = rowLift S p w := by
  refine ⟨row_lift_mem_left_span S c p v w hv hc, ?_⟩
  obtain ⟨l, hl⟩ := dual_row_normalization v hv
  exact ⟨l, hl, normalized_row_recovers S hS l v w hl,
    row_lift_product S c p l v w hl hc⟩

end BMSZ.Counting.JInduction

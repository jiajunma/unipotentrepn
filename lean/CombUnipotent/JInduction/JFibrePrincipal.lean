import CombUnipotent.Annihilator.Powers
import CombUnipotent.JInduction.JRowRange
import CombUnipotent.JInduction.JQuotModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module BMSZ.Counting.Continuation.AV
open scoped Classical MonoidAlgebra

variable {G ι U V Z A E : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup E] [Module ℂ E]

/-- The column span is stable under arbitrary left multiplication. -/
theorem left_column_span_mul (a : MonoidAlgebra ℂ G) (r : MonoidAlgebra ℂ G) (b : MonoidAlgebra ℂ G) (hr : r ∈ leftColumnSpan b) :
    a * r ∈ leftColumnSpan b := by
  rw [left_column_span_eq_range] at hr ⊢
  obtain ⟨x, hx⟩ := hr
  refine ⟨a * x, ?_⟩
  change (a * x) * b = a * r
  rw [mul_assoc, show x * b = r from hx]

end BMSZ.Counting.JInduction

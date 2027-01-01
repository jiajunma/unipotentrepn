import CombUnipotent.JInduction.JRowRange
import CombUnipotent.JInduction.JFibreLeft
import CombUnipotent.JInduction.JQuotModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module BMSZ.Counting.Continuation.AV
open scoped Classical MonoidAlgebra

variable {G ι U V Z A E : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup E] [Module ℂ E]

/-- Left multiplication restricts to a linear endomorphism of the sum. -/
theorem supported_left_endomorphism (c : ι → MonoidAlgebra ℂ G) (a : MonoidAlgebra ℂ G) : ∃ M : supportedSpan c →ₗ[ℂ] supportedSpan c, ∀ w, (M w).val = a * w.val := by
  refine ⟨((LinearMap.mulLeft ℂ a).domRestrict (supportedSpan c)).codRestrict
    (supportedSpan c) (fun w => supported_span_mul c a w), ?_⟩
  intro w
  rfl

end BMSZ.Counting.JInduction

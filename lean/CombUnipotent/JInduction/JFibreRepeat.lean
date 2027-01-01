import CombUnipotent.JInduction.JRowRange
import CombUnipotent.JInduction.JCentralIdem
import CombUnipotent.JInduction.JQuotModel
import CombUnipotent.JInduction.JCentralModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module BMSZ.Counting.Continuation.AV
open scoped Classical MonoidAlgebra

variable {G ι U V Z A E : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup E] [Module ℂ E]

/-- Central multiplication is idempotent on the supported sum. -/
theorem supported_central_twice [Fintype G] [FiniteDimensional ℂ Z] (S : Representation ℂ G Z) (hS : S.IsIrreducible) (c : ι → MonoidAlgebra ℂ G) (M : supportedSpan c →ₗ[ℂ] supportedSpan c) (hm : ∀ w, (M w).val = centralColumn S * w.val) (w : supportedSpan c) : M (M w) = M w := by
  apply Subtype.ext
  rw [hm (M w), hm w, ← mul_assoc, (central_column_idempotent S hS).1]

end BMSZ.Counting.JInduction

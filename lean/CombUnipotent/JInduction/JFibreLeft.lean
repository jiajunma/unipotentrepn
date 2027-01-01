import CombUnipotent.JInduction.JRowRange
import CombUnipotent.JInduction.JFibrePrincipal
import CombUnipotent.JInduction.JQuotCriterion
import CombUnipotent.JInduction.JQuotModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module BMSZ.Counting.Continuation.AV
open scoped Classical MonoidAlgebra

variable {G ι U V Z A E : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup E] [Module ℂ E]

/-- The actual sum of all column spans is a left ideal. -/
theorem supported_span_mul (c : ι → MonoidAlgebra ℂ G) (a : MonoidAlgebra ℂ G) (w : supportedSpan c) : a * w.val ∈ supportedSpan c := by
  have hz : a * (0 : MonoidAlgebra ℂ G) ∈ supportedSpan c := by
    simpa only [mul_zero] using (supportedSpan c).zero_mem
  have ha : ∀ r s : MonoidAlgebra ℂ G,
      a * r ∈ supportedSpan c → a * s ∈ supportedSpan c →
      a * (r + s) ∈ supportedSpan c := by
    intro r s hr hs
    simpa only [mul_add] using (supportedSpan c).add_mem hr hs
  have hm : ∀ (s : ℂ) (r : MonoidAlgebra ℂ G),
      a * r ∈ supportedSpan c → a * (s • r) ∈ supportedSpan c := by
    intro s r hr
    simpa only [mul_smul_comm] using (supportedSpan c).smul_mem s hr
  have hgen : ∀ j r, r ∈ leftColumnSpan (c j) →
      a * r ∈ supportedSpan c := by
    intro j r hr
    have hr' : a * r ∈ leftColumnSpan (c j) :=
      left_column_span_mul a r (c j) hr
    have hle : leftColumnSpan (c j) ≤ supportedSpan c := by
      change leftColumnSpan (c j) ≤
        ⨆ k : ι, leftColumnSpan (c k)
      exact le_iSup (fun k : ι => leftColumnSpan (c k)) j
    exact hle hr'
  have htest : ∀ w : supportedSpan c, a * w.val ∈ supportedSpan c :=
    (supported_subspace_test c (fun r => a * r ∈ supportedSpan c)
      hz ha hm).mpr hgen
  exact htest w

end BMSZ.Counting.JInduction

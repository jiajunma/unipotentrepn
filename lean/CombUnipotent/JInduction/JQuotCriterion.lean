import CombUnipotent.JInduction.JQuotModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι U V Z A B : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B]

/-- A subspace predicate on the sum is equivalent to all its individual tests. -/
theorem supported_subspace_test (c : ι → MonoidAlgebra ℂ G) (Q : MonoidAlgebra ℂ G → Prop) (hz : Q 0) (ha : ∀ r s, Q r → Q s → Q (r + s)) (hm : ∀ (a : ℂ) r, Q r → Q (a • r)) : (∀ w : supportedSpan c, Q w.val) ↔ ∀ j r, r ∈ leftColumnSpan (c j) → Q r := by
  let E : Submodule ℂ (MonoidAlgebra ℂ G) :=
    { carrier := {r | Q r}
      zero_mem' := hz
      add_mem' := by
        intro r s hr hs
        exact ha r s hr hs
      smul_mem' := by
        intro a r hr
        exact hm a r hr }
  constructor
  · intro h j r hr
    have hr' : r ∈ supportedSpan c := by
      exact (le_iSup (fun k : ι => leftColumnSpan (c k)) j) hr
    exact h ⟨r, hr'⟩
  · intro h w
    have hE : supportedSpan c ≤ E := by
      change (⨆ j : ι, leftColumnSpan (c j)) ≤ E
      apply iSup_le
      intro j r hr
      exact h j r hr
    exact hE w.property

end BMSZ.Counting.JInduction

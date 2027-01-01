import CombUnipotent.CountingProof.HOneFIndex
import CombUnipotent.CountingProof.HOnePRange
import CombUnipotent.CountingProof.HeckePrincipal

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V U Z L : Type} [Group W]
variable [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z]

/-- The families are in bijection with the actual principal spans. -/
theorem regular_family_quotient [Fintype W] [Fintype L] (d : Basis W ℂ (W → ℂ)) (S : Resolution W L) : ∃ e : Quotient (Setoid.ker (labelSpan d S)) ≃ Set.range (principalSpan d), ∀ a : L, (e (Quotient.mk _ a)).val = labelSpan d S a := by
  refine ⟨(Setoid.quotientKerEquivRange (labelSpan d S)).trans
    (Set.equivOfEq (labelSpan_range d S)), ?_⟩
  intro a
  rfl

end BMSZ.Counting.Hecke

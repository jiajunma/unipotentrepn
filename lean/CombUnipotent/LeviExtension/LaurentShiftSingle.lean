import CombUnipotent.LeviExtension.LaurentShift
import CombUnipotent.LeviExtension.LaurentSectionValue

/-! # Both operators have the stated values on single monomials -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module

variable {Ω U : Type} [Field Ω] [AddCommGroup U] [Module Ω U]

/-- Both operators have the stated values on single monomials. -/
theorem laurent_shift_single (c : Ω) :
    ∀ (i : ℤ) (u : U),
      laurentShift Ω U (Finsupp.single i u) = Finsupp.single (i + 1) u ∧
        laurentSectionValue U c (Finsupp.single i u) = c ^ i • u := by
  intro i u
  constructor
  · unfold laurentShift
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  · unfold laurentSectionValue
    rw [Finsupp.lsum_single]
    simp

end BMSZ.Theory.LeviExtension.Effective

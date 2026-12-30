import CombUnipotent.LeviExtension.LaurentShift
import CombUnipotent.LeviExtension.LaurentSectionValue
import CombUnipotent.LeviExtension.LaurentShiftSingle

/-! # Evaluation is surjective -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module

variable {Ω U : Type} [Field Ω] [AddCommGroup U] [Module Ω U]

/-- Evaluation is surjective. -/
theorem laurent_section_onto (c : Ω) : Function.Surjective (laurentSectionValue U c) := by
  intro u
  refine ⟨Finsupp.single (0 : ℤ) u, ?_⟩
  rw [(laurent_shift_single c 0 u).2, zpow_zero, one_smul]

end BMSZ.Theory.LeviExtension.Effective

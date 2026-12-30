import CombUnipotent.LeviExtension.LaurentParameterKernel
import CombUnipotent.LeviExtension.LaurentSectionOnto

/-! # Transport evaluation surjectivity through E -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
variable {Ω V U : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup U] [Module Ω U]

/-- Transport evaluation surjectivity through E. -/
theorem laurent_evaluated_onto (E : V ≃ₗ[Ω] (ℤ →₀ U)) (c : Ω) :
    Function.Surjective ((laurentSectionValue U c).comp E.toLinearMap) := by
  intro z
  obtain ⟨y, hy⟩ := laurent_section_onto (U := U) c z
  obtain ⟨x, hx⟩ := E.surjective y
  refine ⟨x, ?_⟩
  change laurentSectionValue U c (E x) = z
  rw [hx, hy]

end BMSZ.Theory.LeviExtension.Effective

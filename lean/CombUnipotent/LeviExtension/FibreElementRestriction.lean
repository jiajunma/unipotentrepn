import CombUnipotent.LeviExtension.PointRangeQuotient

/-! # Changing the coordinates surjectively preserves the span of values -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module

variable {Ω M Z I J : Type} [Field Ω] [AddCommGroup M] [Module Ω M]
    [AddCommGroup Z] [Module Ω Z]

/-- Changing the coordinates surjectively preserves the span of values. -/
theorem fibre_element_restriction (f : I → J) (hf : Function.Surjective f) (B : J → Z → Z) :
    Submodule.span Ω (Set.range (fun v : I × Z ↦ B (f v.1) v.2)) =
      Submodule.span Ω (Set.range (fun v : J × Z ↦ B v.1 v.2)) := by
  apply congrArg (Submodule.span Ω)
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨(f v.1, v.2), rfl⟩
  · rintro ⟨⟨j, z⟩, rfl⟩
    obtain ⟨i, rfl⟩ := hf j
    exact ⟨(i, z), rfl⟩

end BMSZ.Theory.LeviExtension.Effective

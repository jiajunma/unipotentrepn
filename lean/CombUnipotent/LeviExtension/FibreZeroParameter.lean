import CombUnipotent.LeviExtension.PointRangeQuotient

/-! # A zero parameter equation does not enlarge the relations on the residual fibre -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module

variable {Ω M Z I J : Type} [Field Ω] [AddCommGroup M] [Module Ω M]
    [AddCommGroup Z] [Module Ω Z]

/-- A zero parameter equation does not enlarge the relations on the residual fibre. -/
theorem fibre_zero_parameter (B : Option I → Z → Z) (h : ∀ z, B none z = 0) :
    Submodule.span Ω (Set.range (fun v : Option I × Z ↦ B v.1 v.2)) =
      Submodule.span Ω (Set.range (fun v : I × Z ↦ B (some v.1) v.2)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨⟨i, z⟩, rfl⟩
    cases i with
    | none => simp [h]
    | some i =>
      apply Submodule.subset_span
      exact ⟨(i, z), rfl⟩
  · apply Submodule.span_le.mpr
    rintro x ⟨v, rfl⟩
    apply Submodule.subset_span
    exact ⟨(some v.1, v.2), rfl⟩

end BMSZ.Theory.LeviExtension.Effective

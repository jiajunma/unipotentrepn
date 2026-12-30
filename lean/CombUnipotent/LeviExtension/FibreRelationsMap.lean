import CombUnipotent.LeviExtension.PointRangeQuotient

/-! # Mapping a span of values of arbitrary operators along a surjection -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module

variable {Ω M Z I J : Type} [Field Ω] [AddCommGroup M] [Module Ω M]
    [AddCommGroup Z] [Module Ω Z]

/-- Mapping a span of values of arbitrary operators along a surjection. -/
theorem fibre_relations_map (e : M →ₗ[Ω] Z) (he : Function.Surjective e)
    (A : I → M → M) (B : I → Z → Z)
    (h : ∀ i x, e (A i x) = B i (e x)) :
    Submodule.map e (Submodule.span Ω (Set.range (fun v : I × M ↦ A v.1 v.2))) =
      Submodule.span Ω (Set.range (fun v : I × Z ↦ B v.1 v.2)) := by
  have hsets :
      e '' Set.range (fun v : I × M ↦ A v.1 v.2) =
        Set.range (fun v : I × Z ↦ B v.1 v.2) := by
    ext z
    constructor
    · rintro ⟨w, hw, hwz⟩
      rcases hw with ⟨v, rfl⟩
      refine ⟨(v.1, e v.2), ?_⟩
      exact (h v.1 v.2).symm.trans hwz
    · rintro ⟨u, hu⟩
      rcases he u.2 with ⟨x, hx⟩
      refine ⟨A u.1 x, ?_, ?_⟩
      · exact ⟨(u.1, x), rfl⟩
      · calc
          e (A u.1 x) = B u.1 (e x) := h u.1 x
          _ = B u.1 u.2 := by rw [hx]
          _ = z := hu
  rw [Submodule.map_span, hsets]

end BMSZ.Theory.LeviExtension.Effective

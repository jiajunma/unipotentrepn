import CombUnipotent.LeviExtension.CovariantTranslateIso
import CombUnipotent.LeviExtension.RegularTranslateIntertwining

/-! # The change of frame and its inverse at a geometric point -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open scoped TensorProduct
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective

variable {V G U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [AddCommGroup U] [Module ℂ U]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {s : Cover G Q} {H : Subgroup G}
    {Ω : Type} [Field Ω] [Algebra ℂ Ω]

/-- Translation by a character of the full cover has inverse given by
the opposite translates. Evaluation at one after this change of frame
is evaluation at the character on every extended section. -/
theorem geometric_translation (hs : ClassicalCover s) (hl : H ≤ levi s E)
    (D : H → End ℂ U) (χ : CoverRing.ring s →ₐ[ℂ] Ω) :
    ∃ w : (Ω ⊗[ℂ] (covariantModule hE hl D)) ≃ₗ[Ω] (Ω ⊗[ℂ] (covariantModule hE hl D)),
      w.toLinearMap = covariantTranslatePoint hE hs hl D χ ∧
      w.symm.toLinearMap =
        regularOperator (Ω := Ω) (G := G) (U := ↥(covariantModule hE hl D))
          (W := ↥(covariantModule hE hl D)) (regularPointMap χ (covariantModule hE hl D))
          (fun g ↦ covariantTranslate hE hs hl D g⁻¹) ∧
      (LinearMap.baseChange Ω (covariantEvaluation hE hl D)).comp w.toLinearMap =
        geometricPointEvaluation hE hl D χ ∧
      ∀ (c : Ω) (x : covariantModule hE hl D),
        (covariantEvaluation hE hl D).baseChange Ω (w (c ⊗ₜ[ℂ] x)) =
          c • regularPointMap χ U x.val := by
  obtain ⟨w, hw, hi⟩ := covariant_translate_iso hE hs hl D χ
  refine ⟨w, hw, hi, ?_, ?_⟩
  · rw [hw, regular_translate_intertwining]
  · intro c x
    have h := DFunLike.congr_fun hw (c ⊗ₜ[ℂ] x)
    change w (c ⊗ₜ[ℂ] x) = _ at h
    rw [h, regular_translate_at]

end BMSZ.Theory.LeviExtension.CompactBase

import CombUnipotent.LeviExtension.PencilSeriesEntry
import CombUnipotent.LeviExtension.PencilSeriesZero
import CombUnipotent.Orbit.Eigenflag.PencilHull

/-! # Restrict the scalar nonvanishing polynomial along the time coordinate -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module MvPolynomial BMSZ.Orbit.Eigenflag

variable {E α : Type} [AddCommGroup E] [Module ℂ E] [Finite α]
    (e : E ≃ₗ[ℂ] (Option α → ℂ))

/-- Restrict the scalar nonvanishing polynomial along the time coordinate. -/
theorem pencil_series_restrict (P : ℂ → Prop) (h : near_zero (LinearEquiv.funUnique Unit ℂ ℂ).symm P) : near_zero e (fun y ↦ P (e y none)) := by
  classical
  unfold near_zero at h ⊢
  obtain ⟨q, hq0, hq⟩ := h
  refine ⟨MvPolynomial.rename (fun _ : Unit ↦ (none : Option α)) q, ?_, ?_⟩
  · rw [pencil_series_zero]
    exact hq0
  · intro y hy
    rw [pencil_series_entry] at hy
    exact hq (e y none) hy

end BMSZ.Theory.LeviExtension.Effective

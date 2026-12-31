import CombUnipotent.LeviExtension.PencilSeriesEntry
import CombUnipotent.LeviExtension.PencilSeriesZero
import CombUnipotent.LeviExtension.PencilSeriesRestrict
import CombUnipotent.Orbit.Eigenflag.PencilHull

/-! # Renamed pencil polynomials give regularity along the time coordinate -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module MvPolynomial BMSZ.Orbit.Eigenflag

variable {E α : Type} [AddCommGroup E] [Module ℂ E] [Finite α]
    (e : E ≃ₗ[ℂ] (Option α → ℂ))
    {V : Type} [AddCommGroup V] [Module ℂ V]

/-- Renamed pencil polynomials give regularity along the time coordinate. -/
theorem pencil_series_map (f : ℂ → ℂ)
    (hf : regular (LinearEquiv.funUnique Unit ℂ ℂ).symm f) :
    regular e (fun y ↦ f (e y none)) := by
  unfold regular rational_value at hf ⊢
  rcases hf with ⟨p, q, hq0, hP, h_origin⟩
  have hq_eval : aeval (0 : Option α → ℂ)
        (MvPolynomial.rename (fun _ : Unit ↦ (none : Option α)) q) =
      aeval (0 : Unit → ℂ) q := pencil_series_zero q
  have hp_eval : aeval (0 : Option α → ℂ)
        (MvPolynomial.rename (fun _ : Unit ↦ (none : Option α)) p) =
      aeval (0 : Unit → ℂ) p := pencil_series_zero p
  refine ⟨MvPolynomial.rename (fun _ : Unit ↦ (none : Option α)) p,
    MvPolynomial.rename (fun _ : Unit ↦ (none : Option α)) q, ?_, ?_, ?_⟩
  · intro hzero
    rw [hq_eval] at hzero
    exact hq0 hzero
  · have hr := pencil_series_restrict e
      (fun z : ℂ ↦
        aeval ((LinearEquiv.funUnique Unit ℂ ℂ).symm z) q * f z =
          aeval ((LinearEquiv.funUnique Unit ℂ ℂ).symm z) p) hP
    unfold near_zero at hr ⊢
    rcases hr with ⟨r, hr0, hr⟩
    refine ⟨r, hr0, ?_⟩
    intro y hy
    have hPy := hr y hy
    rw [pencil_series_entry q (e y), pencil_series_entry p (e y)]
    exact hPy
  · rw [hq_eval, hp_eval]
    simpa using h_origin

end BMSZ.Theory.LeviExtension.Effective

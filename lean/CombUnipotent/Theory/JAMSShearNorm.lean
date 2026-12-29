import CombUnipotent.Theory.JAMSPeriodFlux
import CombUnipotent.Theory.JAMSPeriodFluxProofs
import CombUnipotent.Theory.JAMSPeriodFluxIdentities

/-! # The lower shear preserves the coefficient norm over a period -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo

open MeasureTheory
open scoped Real

/-- The second argument is the derivative in the shear variable. Its joint
continuity is checked on a fixed vector. No topological assumption on the
angular derivative as an operator on the whole space is required. -/
def ShearEquation (f g : ℝ → ℝ → ℂ) : Prop :=
  Continuous (Function.uncurry f) ∧ Continuous (Function.uncurry g) ∧
    ∀ s t, HasDerivAt (fun r ↦ f r t) (g s t) s ∧
      ∃ u, HasDerivAt (f s) u t ∧
        g s t = (-Real.sin t * Real.cos t) • f s t - (Real.sin t ^ 2) • u

theorem shear_norm (f g : ℝ → ℝ → ℂ) (h : ShearEquation f g) (s : ℝ) :
    (∫ t in (0 : ℝ)..2 * π, ‖f s t‖ ^ 2) = ∫ t in (0 : ℝ)..2 * π, ‖f 0 t‖ ^ 2 := by
  obtain ⟨hf, hg, he⟩ := h
  let d := fun r t ↦ 2 * inner ℝ (f r t) (g r t)
  have hd : Continuous (Function.uncurry d) :=
    continuous_const.mul (hf.inner hg)
  have hdf : ∀ r t, HasDerivAt (fun x ↦ ‖f x t‖ ^ 2) (d r t) r :=
    fun r t ↦ (he r t).1.norm_sq
  refine constant_integral (fun x ↦ ∫ t in (0 : ℝ)..2 * π, ‖f x t‖ ^ 2) (fun r ↦ ?_) s
  have hc : Continuous (d r) := hd.comp (continuous_const.prodMk continuous_id)
  obtain ⟨C, hC⟩ := rectangle_bound d hd r (2 * π)
  have hder := differentiation_on_period (fun x t ↦ ‖f x t‖ ^ 2) d r (2 * π) C
    Real.two_pi_pos (fun _ ↦ (hf.comp (continuous_const.prodMk continuous_id)).norm.pow 2)
    hc hC hdf
  have hz : (∫ t in (0 : ℝ)..2 * π, d r t) = 0 := by
    refine flux_integral (f r) (d r) hc (fun t ↦ ?_)
    obtain ⟨hu, u, ht, heq⟩ := he r t
    rw [heq] at hu
    have hder' := norm_shear_derivative (fun x ↦ f x t) u r t hu
    rw [(hdf r t).unique hder']
    exact flux_derivative _ _ _ ht
  rw [hz] at hder
  exact hder

end BMSZ.Theory.Paper.JAMS.RankTwo

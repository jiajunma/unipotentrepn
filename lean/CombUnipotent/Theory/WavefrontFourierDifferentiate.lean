import CombUnipotent.Theory.WavefrontFourierUnder

/-! # Differentiation under the integral at every order -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology Module
open scoped Classical ContDiff SchwartzMap FourierTransform RealInnerProductSpace

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace P]
    {μ : Measure P} {f : P → E → ℂ}

variable [CompleteSpace E]

theorem UniformFamily.derivative (h : UniformFamily μ f) (n : ℕ) (x : E) :
    HasFDerivAt (fun y ↦ ∫ p, jet f n y p ∂μ)
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) ↦ E) ℂ)
        (∫ p, jet f (n+1) x p ∂μ)) x := by
  refine derivative_under (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) ↦ E) ℂ)
    (jet f n) (jet f (n+1)) (h.integrable n) (h.integrable (n+1)) (h.bound (n+1)) ?_ x
  intro p y
  have hx := (h.regular p).differentiable_iteratedFDeriv (m := n) (by simp) y
  have hD : HasFDerivAt (iteratedFDeriv ℝ n (f p))
      (fderiv ℝ (iteratedFDeriv ℝ n (f p)) y) y := hx.hasFDerivAt
  rw [fderiv_iteratedFDeriv] at hD
  exact hD

theorem UniformFamily.iterated (h : UniformFamily μ f) (n : ℕ) :
    iteratedFDeriv ℝ n (fun x ↦ ∫ p, f p x ∂μ) = fun x ↦ ∫ p, jet f n x p ∂μ := by
  induction n with
  | zero =>
    funext x
    rw [iteratedFDeriv_zero_eq_comp]
    let L := (continuousMultilinearCurryFin0 ℝ E ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap
    exact (L.integral_comp_comm (h.value x)).symm
  | succ n ih =>
    funext x
    rw [iteratedFDeriv_succ_eq_comp_left,ih,Function.comp_apply,(h.derivative n x).fderiv]
    exact LinearIsometryEquiv.symm_apply_apply _ _

end BMSZ.Theory.WavefrontRow.Incidence.Germs

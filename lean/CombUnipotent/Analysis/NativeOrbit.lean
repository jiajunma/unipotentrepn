import CombUnipotent.Analysis.NativeAverage
import CombUnipotent.Analysis.NativeVariation
import CombUnipotent.Analysis.OpenCellClosureTensorSmooth

/-!
# Smoothness of any one-parameter lift of a smooth phase action

Conjugate a rank-one Heisenberg average by the implementer. This
differentiates the product of an orbit and a fixed scalar coefficient.
The choice of an averaged window allows division at the identity.
-/

noncomputable section
namespace BMSZ.Analysis.Heisenberg

open Real Heisenberg.Fourier Kernel MeasureTheory Filter Topology
open scoped ContDiff
attribute [local instance] Kernel.schwartz_poly

variable {l : ℕ} (T : ℝ → Implementer l) (B : ℝ → Parameters l →L[ℝ] Parameters l)
  (h₀ : ∀ u, (T 0).op u = u)
  (ha : ∀ t s u, (T (t+s)).op u = (T t).op ((T s).op u))
  (hc : ∀ u, Continuous fun t ↦ (T t).op u)
  (hs : ContDiff ℝ ∞ B)
  (he : ∀ t z, (T t).sym (coordinates l z) = coordinates l (B t z))

include he in
theorem moving_packet (v f : Model l) (L : Model l →L[ℂ] ℂ) (t : ℝ) :
    (∫ z, amplitude (lift l (bar v)) (lift l f) z * L (rho (coordinates l (B t (arguments z))) v)) =
      pairing v ((T t).op v) * L ((T t).op f) := by
  let u := (T t).op.symm v
  have h := rank_one_integral u v f (L.comp (T t).op.toContinuousLinearMap)
  have hv : (T t).op u = v := (T t).op.apply_symm_apply v
  rw [← (T t).iso u v, hv] at h
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun z ↦ ?_)) h.symm
  change amplitude _ _ z * L (rho (coordinates l (B t (arguments z))) v) =
    amplitude _ _ z * L ((T t).op (rho (displacement z) u))
  rw [(T t).cov, hv, ← he, arguments, Equiv.apply_symm_apply]

include he hs in
theorem packet_derivative (v f : Model l) :
    ∃ w, ∀ L : Model l →L[ℂ] ℂ, HasDerivAt
      (fun t ↦ pairing v ((T t).op v) * L ((T t).op f)) (L w) 0 := by
  have hj (z : Parameters l) (t) (L : Model l →L[ℂ] ℂ) :
      HasDerivAt (fun s ↦ L (rho (coordinates l (B s z)) v))
        (L (variation v (B t z, deriv B t z))) t := by
    have hd : HasDerivAt (fun s ↦ B s z) (deriv B t z) t := by
      simpa using (((hs.differentiable (by simp)) t).hasDerivAt.clm_apply (hasDerivAt_const t z))
    rw [variation_apply]
    exact (orbit_derivative v L (B t z)).comp_hasDerivAt t hd
  obtain ⟨w, hw⟩ := differentiate_packet (lift l (bar v)) (lift l f) (rho_polynomial v)
    (variation_polynomial v) arguments_continuous arguments_bound hs.continuous
    (hs.continuous_deriv (by simp)) hj
  refine ⟨w, fun L ↦ ?_⟩
  simpa only [moving_packet T B he v f L] using hw L

include h₀ ha hc hs he in
theorem implementer_smooth (f : Model l) (L : Model l →L[ℂ] ℂ) :
    ContDiff ℝ ∞ fun t ↦ L ((T t).op f) := by
  obtain ⟨v, hv, h⟩ := average_window T h₀ ha hc
  let b := fun t ↦ pairing v ((T t).op v)
  have hz : b 0 = pairing v v := by unfold b; rw [h₀]
  have hn : b 0 ≠ 0 := hz ▸ hv
  refine smooth_of_orbit_derivatives T ha (fun x ↦ ?_) f L
  obtain ⟨w, hw⟩ := packet_derivative T B hs he v x
  refine ⟨(b 0)⁻¹ • (w - deriv b 0 • x), fun M ↦ ?_⟩
  let F (t : ℝ) := M ((T t).op x)
  have h₁ : HasDerivAt (fun t ↦ b t * F t) (M w) 0 := hw M
  have h₂ : DifferentiableAt ℝ b 0 := h 0
  have h₃ : DifferentiableAt ℝ F 0 := by
    refine (h₁.differentiableAt.div h₂ hn).congr_of_eventuallyEq ?_
    filter_upwards [h₂.continuousAt.eventually_ne hn] with t ht
    exact (mul_div_cancel_left₀ (F t) ht).symm
  have e := h₁.unique (h₂.hasDerivAt.mul h₃.hasDerivAt)
  rw [map_smul, map_sub, map_smul, smul_eq_mul, smul_eq_mul, e, show F 0 = M x by unfold F; rw [h₀],
    add_sub_cancel_left, inv_mul_cancel_left₀ hn]
  exact h₃.hasDerivAt

end BMSZ.Analysis.Heisenberg

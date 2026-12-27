import CombUnipotent.Analysis.OpenCellCompactExtensionRetract

/-! # Continuous invariant jets imply ordinary smoothness -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
open Induction Induction.Packing
namespace Extension
variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Set (ℝ → H)}
  {u : E → H}
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : H → ℂ}
open Asymptotics
variable [CompleteSpace E] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  {R : H →* A}

omit [CompleteSpace E] in
theorem translated {v : A → E} (hv : v 1 = 0) (hv' : ContDiffAt ℝ ∞ v 1)
    (he : ∀ᶠ h in 𝓝 1, u (v (R h)) = h) {L : H → E →L[ℝ] ℂ}
    (hL : ∀ y, HasFDerivAt (fun z ↦ f (y*u z)) (L y) 0)
    {x : X → H} (hx : Continuous x) (hd : ContDiff ℝ ∞ (R ∘ x)) (t : X) :
    HasFDerivAt (f ∘ x) ((L (x t)).comp ((fderiv ℝ v 1).comp
      (((ContinuousLinearMap.mul ℝ A) (R (x t)⁻¹)).comp (fderiv ℝ (R ∘ x) t)))) t := by
  let y := x t
  let r (s) := y⁻¹ * x s
  have hr : r t = 1 := inv_mul_cancel _
  have hr' : R (r t) = 1 := by rw [hr,map_one]
  have hr'' : v (R (r t)) = 0 := by rw [hr',hv]
  have hd' : HasFDerivAt (R ∘ r)
      (((ContinuousLinearMap.mul ℝ A) (R y⁻¹)).comp (fderiv ℝ (R ∘ x) t)) t := by
    simp only [Function.comp_def,r,map_mul]
    exact ((ContinuousLinearMap.mul ℝ A) (R y⁻¹)).hasFDerivAt.comp t
      (hd.differentiable (by simp) t).hasFDerivAt
  have hm : HasFDerivAt v (fderiv ℝ v 1) ((R ∘ r) t) := by
    rw [Function.comp_apply,hr']
    exact (hv'.differentiableAt (by simp)).hasFDerivAt
  have hn : HasFDerivAt (fun z ↦ f (y*u z)) (L y) ((v ∘ R ∘ r) t) := by
    rw [Function.comp_apply,Function.comp_apply,hr'']
    exact hL y
  apply (hn.comp t (hm.comp t hd')).congr_of_eventuallyEq
  have ht : Tendsto r (𝓝 t) (𝓝 1) := (continuous_const.mul hx).tendsto' _ _ hr
  filter_upwards [ht.eventually he] with s hs
  simp only [Function.comp_apply,hs,r,mul_inv_cancel_left]

omit [CompleteSpace E] in
theorem Product.regularity (h : Product V u) {v : A → E}
    (hv : v 1 = 0) (hv' : ContDiffAt ℝ ∞ v 1)
    (he : ∀ᶠ h in 𝓝 1, u (v (R h)) = h)
    {x : X → H} (hx : Continuous x) (hd : ContDiff ℝ ∞ (R ∘ x))
    (hi : ContDiff ℝ ∞ (fun t ↦ R (x t)⁻¹))
    {n : ℕ} (hf : order V f n) : ContDiff ℝ n (f ∘ x) := by
  induction n generalizing f with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact hf.continuous.comp hx
  | succ n ih =>
    obtain ⟨L,hL,hL'⟩ := h.first hf x (fun _ hg ↦ ih hg)
    have hf' := translated hv hv' he hL' hx hd
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun t ↦ (hf' t).differentiableAt,by simp,?_⟩
    rw [show fderiv ℝ (f ∘ x) = _ from funext fun t ↦ (hf' t).fderiv]
    exact hL.clm_comp (contDiff_const.clm_comp
      ((((ContinuousLinearMap.mul ℝ A).contDiff.comp hi).of_le (by simp)).clm_comp
        (hd.fderiv_right (by simp))))

end Extension
end Compact
end BMSZ.Analysis.OpenCell

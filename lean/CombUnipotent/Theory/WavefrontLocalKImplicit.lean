import CombUnipotent.Theory.WavefrontLocalKCriterion
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! # The local root of a submersion in the second variable -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology Module
open scoped Classical ContDiff SchwartzMap FourierTransform RealInnerProductSpace

variable {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem read_implicit [CompleteSpace E] [FiniteDimensional ℝ F]
    {f : E × F → F} {x : E} (hs : ContDiff ℝ 1 f) (hx : f (x,0) = 0)
    (hd : ∀ v, fderiv ℝ (fun y ↦ f (x,y)) 0 v = (2 : ℝ) • v) :
    ∃ r : E → F, r x = 0 ∧ ContDiffAt ℝ 1 r x ∧
      (∀ᶠ t in 𝓝 x, f (t,r t) = 0) ∧
      ∀ᶠ p in 𝓝 (x,0), f p = 0 ↔ r p.1 = p.2 := by
  let a := (x,(0 : F))
  let B := ContinuousLinearMap.inr ℝ E F
  have hb : HasFDerivAt (fun y : F ↦ (x,y)) B 0 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have he : (fderiv ℝ f a).comp B = (2 : ℝ) • ContinuousLinearMap.id ℝ F := by
    rw [← ((hs.differentiable one_ne_zero a).hasFDerivAt.comp 0 hb).fderiv]
    exact ContinuousLinearMap.ext hd
  have hi : ((fderiv ℝ f a).comp B).IsInvertible := by
    rw [he]
    exact ⟨(LinearEquiv.smulOfNeZero ℝ F (2 : ℝ) (by norm_num)).toContinuousLinearEquiv,rfl⟩
  have h : ContDiffAt ℝ 1 f a := hs.contDiffAt
  refine ⟨h.implicitFunction one_ne_zero hi,h.implicitFunction_apply_self one_ne_zero hi,
    h.contDiffAt_implicitFunction one_ne_zero hi,?_,?_⟩
  · exact (h.eventually_apply_implicitFunction one_ne_zero hi).mono fun _ he' ↦ he'.trans hx
  exact (h.eventually_apply_eq_iff_implicitFunction one_ne_zero hi).mono
    fun v he' ↦ by
      change f v = f (x,0) ↔ _ at he'
      rwa [hx] at he'

end BMSZ.Theory.WavefrontRow.Incidence.Germs

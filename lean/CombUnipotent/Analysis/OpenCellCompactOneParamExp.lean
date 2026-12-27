import CombUnipotent.Analysis.OpenCellCompactOneParamLift

/-! # Exponentials preserve the form and all auxiliary operators -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
namespace OneParam
open Cayley ContinuousLinearMap NormedSpace
variable {W I : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  (F : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (a : I → W →ₗ[ℝ] W)

theorem exp_preserves (X : W →L[ℝ] W) (hx : X ∈ lie F a) (t : ℝ) :
    Cayley.group F a (exp (t • X)) := by
  have := FiniteDimensional.completeSpace ℝ W
  constructor
  · intro x y
    let g := fun t : ℝ ↦ F (exp (t • X) x) (exp (t • X) y)
    have hd (r : ℝ) (u : W) :
        HasDerivAt (fun s : ℝ ↦ exp (s • X) u) (X (exp (r • X) u)) r := by
      have h := (hasDerivAt_exp_smul_const' X r).clm_apply (hasDerivAt_const r u)
      rw [map_zero,add_zero] at h
      exact h
    have hg (r : ℝ) : HasDerivAt g 0 r := by
      let L₀ : W →ₗ[ℝ] W →L[ℝ] ℝ := {
        toFun := fun w ↦ (F w).toContinuousLinearMap
        map_add' := by intro x y; ext z; change F (x+y) z = F x z + F y z; rw [map_add]; rfl
        map_smul' := by intro t x; ext z; change F (t • x) z = t • F x z; rw [map_smul]; rfl }
      let L : W →L[ℝ] W →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (𝕜 := ℝ)
        (E := W) (F' := W →L[ℝ] ℝ) L₀
      have h := (L.hasFDerivAt.comp_hasDerivAt r (hd r x)).clm_apply (hd r y)
      exact (hx.1 (exp (r • X) x) (exp (r • X) y)) ▸ h
    have h := is_const_of_deriv_eq_zero (f := g) (fun r ↦ (hg r).differentiableAt)
      (fun r ↦ (hg r).deriv) t 0
    change g t = _
    rw [h]
    simp [g]
  · intro i x
    have h : Commute X (a i).toContinuousLinearMap := ContinuousLinearMap.ext (hx.2 i)
    exact DFunLike.congr_fun (h.smul_left t).exp_left.eq x
end OneParam
end Compact
end BMSZ.Analysis.OpenCell

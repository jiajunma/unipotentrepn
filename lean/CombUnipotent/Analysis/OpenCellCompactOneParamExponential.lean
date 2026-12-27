import CombUnipotent.Analysis.OpenCellCompactOneParamExp

/-! # Exponentials as global directions of the matrix cover -/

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
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T1Space G]
  (T : G →* (W →L[ℝ] W)) (V : Submodule ℝ (W →L[ℝ] W))
  (hc : IsClosedMap T) (hk : {g | T g = 1}.Finite)
  (he : ∀ X ∈ V, ∀ t : ℝ, exp (t • X) ∈ Set.range T)

include hc hk he in
theorem direction (X : V) :
    ∃ d : ℝ → G, Direction d ∧ ∀ t, T (d t) = exp (t • X.val) := by
  have := FiniteDimensional.completeSpace ℝ W
  let f := fun t : ℝ ↦ exp (t • X.val)
  have h : ContinuousAt f 0 := (hasDerivAt_exp_smul_const X.val (0:ℝ)).continuousAt
  have h0 : f 0 = 1 := by simp [f]
  have ha (s t : ℝ) : f (s+t) = f s * f t := by
    unfold f
    rw [_root_.add_smul]
    exact exp_add_of_commute_of_mem_ball (((Commute.refl X.val).smul_left s).smul_right t)
      ((expSeries_radius_eq_top ℝ (W →L[ℝ] W)).symm ▸ edist_lt_top _ _)
      ((expSeries_radius_eq_top ℝ (W →L[ℝ] W)).symm ▸ edist_lt_top _ _)
  obtain ⟨d,hd,h'⟩ := lift T hc hk f h h0 ha (Eventually.of_forall (he _ X.prop))
  exact ⟨d,hd,congrFun h'⟩

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

omit [TopologicalSpace G] [IsTopologicalGroup G] [T1Space G] in
theorem direction_derivative {X : W →L[ℝ] W} {d : ℝ → G}
    (h : ∀ t, T (d t) = exp (t • X)) (a : N →L[ℝ] ℝ) :
    HasStrictFDerivAt (fun z ↦ T (d (a z))) ((toSpanSingleton ℝ X).comp a) 0 := by
  have := FiniteDimensional.completeSpace ℝ W
  have hg := (hasStrictDerivAt_exp_smul_const X (0:ℝ)).hasStrictFDerivAt
  rw [zero_smul,exp_zero,one_mul,← map_zero a] at hg
  simp_rw [h]
  exact hg.comp 0 a.hasStrictFDerivAt
end OneParam
end Compact
end BMSZ.Analysis.OpenCell

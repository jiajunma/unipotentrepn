import CombUnipotent.Howe.TraceClosure

/-!
# A nilpotent orbit approaches zero

The chosen real scalar product is used only to take a minimum.
The conclusion applies in every linear coordinate system.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis Analysis.Polar.Lie Analysis.RootDensity ClassicalSpace
open LinearMap Metric NormedSpace
open scoped Classical Matrix.Norms.Operator RealInnerProductSpace

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {R : Signature}
  {G : Type} [Group G] [TopologicalSpace G] (M : C.MatrixModel G)

theorem contract_nilpotent (R : Signature) {X : real C} (hx : IsNilpotent X.val)
    {W : Type} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    [ContinuousSMul ℝ W] (F : real C →ₗ[ℝ] W) :
    (0 : W) ∈ closure (F '' realOrbit M X) := by
  let _ : NormedAddCommGroup (real C) := (realCore C R).toNormedAddCommGroup
  let _ : InnerProductSpace ℝ (real C) := InnerProductSpace.ofCore (realCore C R).toCore
  have := FiniteDimensional.proper ℝ (real C)
  have hne : (realOrbit M X).Nonempty := ⟨_,1,rfl⟩
  obtain ⟨Y,hY,hmin⟩ := isClosed_closure.exists_infDist_eq_dist hne.closure 0
  have hm (g : G) : ‖Y‖ ≤ ‖adjointOp M g Y‖ := by
    have ht := infDist_le_dist_of_mem (x := 0) (closure_adjoint M hY g)
    rwa [hmin,dist_zero_left,dist_zero_left] at ht
  have he : Y = 0 := by
    apply stationary_zero R Y (closure_nilpotent M hx hY)
    intro H
    let f (t : ℝ) := adjointOp M (realPath M H t) Y
    have h0 : f 0 = Y := path_start M H Y
    have hh : IsLocalMin (fun t ↦ ‖f t‖^2) 0 := by
      refine Filter.Eventually.of_forall fun t ↦ ?_
      change ‖f 0‖^2 ≤ ‖f t‖^2
      rw [h0]
      exact pow_le_pow_left₀ (norm_nonneg _) (hm _) _
    have hd : HasDerivAt f (bracketReal H Y) 0 := real_variation M LinearMap.id H Y
    have hz := hh.hasDerivAt_eq_zero hd.norm_sq
    rw [h0] at hz
    exact (mul_eq_zero.mp hz).resolve_left two_ne_zero
  have h := mem_closure_image F.continuous_of_finiteDimensional.continuousAt hY
  rwa [he,map_zero] at h

end BMSZ.Howe.Scale

import CombUnipotent.Analysis.OpenCellGeometryKernelGramMatrix

/-! # The defining invariant form provides the linear inverse operation -/

noncomputable section
namespace BMSZ.ClassicalSpace.MatrixModel
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [InnerProductSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
  {C : ClassicalSpace V} {G : Type*} [Group G] [TopologicalSpace G] (M : C.MatrixModel G)

def form (C : ClassicalSpace V) : V ≃L[ℝ] V :=
  LinearEquiv.toContinuousLinearEquiv {
    toLinearMap := C.L.restrictScalars ℝ
    invFun := fun v ↦ C.d • C.L v
    left_inv := by
      intro x
      change C.d • C.L (C.L x) = _
      rw [C.L_sq,smul_smul,C.d_sq,one_smul]
    right_inv := by
      intro x
      change C.L (C.d • C.L x) = _
      rw [map_smul,C.L_sq,smul_smul,C.d_sq,one_smul] }

theorem realMatrix_form (hh : ∀ x y, ⟪x,y⟫_ℝ = (C.h y x).re)
    (g : G) (x y : V) :
    ⟪M.realMatrix g x,form C (M.realMatrix g y)⟫_ℝ = ⟪x,form C y⟫_ℝ := by
  rw [hh,hh]
  change (C.h (C.L ((M.rep g).val y)) ((M.rep g).val x)).re = (C.h (C.L y) x).re
  simp only [h,C.L_sq,map_smul,LinearMap.smul_apply]
  rw [(M.rep g).property.2 x,(M.rep g).property.1 y (C.J x)]

omit [FiniteDimensional ℝ V] in
theorem realMatrix_isometric (hh : ∀ x y, ⟪x,y⟫_ℝ = (C.h y x).re)
    {g : G} (hg : g ∈ M.compact) (x : V) : ‖M.realMatrix g x‖ = ‖x‖ :=
  M.realMatrix_compact (fun v ↦ by rw [← hh,real_inner_self_eq_norm_sq]) hg x

end BMSZ.ClassicalSpace.MatrixModel

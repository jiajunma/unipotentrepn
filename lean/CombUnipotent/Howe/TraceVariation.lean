import CombUnipotent.Howe.TraceStationary

/-!
# First variation along a real conjugacy class

Work with the actual real group in the matrix model. The target
of the derivative may use any norm, independently of a norm on V.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis Analysis.Polar.Lie Analysis.RootDensity ClassicalSpace
open LinearMap Metric NormedSpace
open scoped Classical Matrix.Norms.Operator RealInnerProductSpace

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {R : Signature}
  {G : Type} [Group G] [TopologicalSpace G] (M : C.MatrixModel G)

def realPath (H : real C) (t : ℝ) : G :=
  M.rep.symm ⟨exEquiv (matrices C) (t • H.val),
    ex_real (matrices C) ((real C).smul_mem t H.prop)⟩

theorem path_matrix (H : real C) (t : ℝ) :
    mat M (realPath M H t) = exp (t • matrices C H.val) := by
  change matrices C ((M.rep (realPath M H t)).val.toLinearMap) = _
  rw [realPath,MulEquiv.apply_symm_apply,← map_smul]
  exact ex_map _ _

theorem path_inverse_matrix (H : real C) (t : ℝ) :
    mat M (realPath M H t)⁻¹ = exp (t • (-matrices C H.val)) := by
  rw [smul_neg]
  have h : mat M (realPath M H t) * exp (-(t • matrices C H.val)) = 1 := by
    rw [path_matrix]
    exact Analysis.Polar.Tangent.exp_inv _
  rw [← mul_one (mat M _),← h,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]

theorem path_start (H X : real C) : adjointOp M (realPath M H 0) X = X := by
  have h : realPath M H 0 = 1 := by
    apply mat_injective M
    rw [path_matrix,zero_smul,exp_zero,map_one]
  apply Subtype.ext
  simp [adjointOp,h]

theorem matrix_variation (H X : real C) :
    HasDerivAt (fun t ↦ matrices C (adjointOp M (realPath M H t) X).val)
      (matrices C (bracketReal H X).val) 0 := by
  have he (g : G) :
      matrices C (adjointOp M g X).val = mat M g * matrices C X.val * mat M g⁻¹ := by
    simp only [adjointOp,map_mul]
    rfl
  simp only [he,path_matrix,path_inverse_matrix]
  have h := ((Analysis.Positive.ClassicalRoots.Native.variation (matrices C H.val)).mul_const
    (matrices C X.val)).mul (Analysis.Positive.ClassicalRoots.Native.variation (-matrices C H.val))
  simpa only [zero_smul,exp_zero,mul_neg,mul_one,one_mul,sub_eq_add_neg,Pi.mul_def,bracketReal,
    map_neg,map_add,map_mul] using! h

theorem real_variation {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : real C →ₗ[ℝ] W) (H X : real C) :
    HasDerivAt (fun t ↦ F (adjointOp M (realPath M H t) X)) (F (bracketReal H X)) 0 := by
  let A := (matrices C).toLinearMap.comp (real C).subtype
  obtain ⟨B,hB⟩ := A.exists_leftInverse_of_injective (ker_eq_bot.mpr
    ((matrices C).injective.comp Subtype.val_injective))
  let P := (F.comp B).toContinuousLinearMap
  have h (Y : real C) : P (matrices C Y.val) = F Y :=
    congrArg F (DFunLike.congr_fun hB Y)
  rw [← h (bracketReal H X)]
  have e : (fun t ↦ F (adjointOp M (realPath M H t) X)) =
      P ∘ (fun t ↦ matrices C (adjointOp M (realPath M H t) X).val) :=
    funext fun _ ↦ (h _).symm
  rw [e]
  exact P.hasFDerivAt.comp_hasDerivAt 0 (matrix_variation M H X)

end BMSZ.Howe.Scale

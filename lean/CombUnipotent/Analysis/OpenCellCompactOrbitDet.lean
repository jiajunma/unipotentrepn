import CombUnipotent.Analysis.OpenCellCompactOrbitCompact

/-! # The determinant of the diagonal block and its modulus -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
open Induction Induction.Packing Kernel
variable {G H S X J : Type*} [Group G] [Group H] [Group S] [Group X] [Group J]
  {m : G →* H} {η : S →* H} {j : X →* H} {a : G →* J} {b : H →* J}
  {Z D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ Z] [FiniteDimensional ℝ D]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {A : G →* (U →L[ℝ] U)} {B : H →* (D →L[ℝ] D)}
  {Q : Gram.Parabolic m η j} {Y : Gram.Witt Q A B Z}
  {T : J →* ((U × D) →L[ℝ] (U × D))} {P : Subgroup J}
  {L : Type*} [Group L] {i₁ : L →* G} {j₁ : L →* X}

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ Z] in
theorem middle_det (Y : Gram.Witt Q A B Z) (g : G) :
    |LinearMap.det (A g).toLinearMap| = 1 := by
  let e := stdOrthonormalBasis ℝ U
  have he : LinearMap.det (A g⁻¹).toLinearMap = LinearMap.det (A g).toLinearMap := by
    rw [Gram.inverse_eq A Y.J Y.form]
    change LinearMap.det (Y.J.symm.toLinearEquiv.toLinearMap.comp
      ((ContinuousLinearMap.adjoint (A g)).toLinearMap.comp Y.J.symm.toLinearEquiv.symm.toLinearMap)) = _
    rw [LinearMap.det_conj _ Y.J.symm.toLinearEquiv,← ContinuousLinearMap.adjoint_toLinearMap,
      ← LinearMap.det_toMatrix e.toBasis,LinearMap.toMatrix_adjoint,Matrix.det_conjTranspose,
      LinearMap.det_toMatrix,star_trivial]
  have h : (LinearMap.det (A g).toLinearMap)^2 = 1 := by
    have hm : (A g).toLinearMap.comp (A g⁻¹).toLinearMap = LinearMap.id := by
      change ((A g)*(A g⁻¹)).toLinearMap = _
      rw [← map_mul,mul_inv_cancel,map_one]; rfl
    rw [sq]
    simpa only [LinearMap.det_comp,he,LinearMap.det_id] using congrArg LinearMap.det hm
  rcases sq_eq_one_iff.mp h with e | e <;> simp [e]

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ U] [FiniteDimensional ℝ Z] in
def planeMap (Y : Gram.Witt Q A B Z) : U × Z →ₗ[ℝ] U × D :=
  { toFun := fun x ↦ plane Y x.1 x.2
    map_add' := fun x y ↦ by simp [plane,add_add_add_comm]
    map_smul' := fun c x ↦ by simp [plane,smul_add] }

omit [FiniteDimensional ℝ U] in
def planeProject (Y : Gram.Witt Q A B Z) : U × D →ₗ[ℝ] U × Z :=
  { toFun := fun x ↦ (x.1,ContinuousLinearMap.adjoint Y.l.toContinuousLinearMap (x.2-Y.j x.1))
    map_add' := fun x y ↦ by
      simp only [Prod.fst_add,Prod.snd_add,map_add,map_sub,Prod.mk_add_mk]
      congr 1
      abel
    map_smul' := fun c x ↦ by simp [smul_sub] }

def planeEnd (Y : Gram.Witt Q A B Z) (T : J →* ((U × D) →L[ℝ] (U × D))) (g : J) :=
  (planeProject Y).comp ((T g).toLinearMap.comp (planeMap Y))

omit [FiniteDimensional ℝ U] in
theorem plane_left (Y : Gram.Witt Q A B Z) (u z) :
    planeProject Y (plane Y u z) = (u,z) := by
  change (u,ContinuousLinearMap.adjoint Y.l.toContinuousLinearMap (Y.j u + Y.l z - Y.j u)) = _
  rw [add_sub_cancel_left,Gram.left_inverse]

theorem double_of_modulus (R : Diagonal Y P T a b)
    {δ : J → ℝ≥0} {s : ℝ}
    (h : ∀ t ∈ P, (δ t : ℝ) = |LinearMap.det (planeEnd Y T t)| ^ s) :
    Double P δ a b m := by
  refine ⟨R.commute,R.diagonal,fun g ↦ ?_⟩
  have he : planeEnd Y T (a g * b (m g)) =
      (A g).toLinearMap.prodMap (LinearMap.id : Z →ₗ[ℝ] Z) := by
    apply LinearMap.ext
    intro x
    change planeProject Y (T _ (plane Y x.1 x.2)) = (A g x.1,x.2)
    rw [R.diagonal_matrix,plane_left]
  apply NNReal.eq
  rw [h _ (R.diagonal _),he,LinearMap.det_prodMap,LinearMap.det_id,mul_one,
    middle_det Y,Real.one_rpow,NNReal.coe_one]

end Compact
end BMSZ.Analysis.OpenCell

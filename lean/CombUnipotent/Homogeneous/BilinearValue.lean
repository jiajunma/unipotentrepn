import CombUnipotent.Homogeneous.VectorValue

/-! # Characters respect bilinear equations between vector-valued functions -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {K X Y Z : Type*} [Field K]
variable {A : CoordAlg K X} {χ : A →ₐ[K] K}
  {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {v u : X → V} {a b : V}

theorem VectorValue.bilinear [FiniteDimensional K V] (hv : VectorValue χ v a)
    {w : X → W} {c : W} (hw : VectorValue χ w c) (F : V →ₗ[K] W →ₗ[K] K) :
    HasValue χ (fun t ↦ F (v t) (w t)) (F a c) := by
  let e := Module.finBasis K V
  have he (z : V) (y : W) : F z y = ∑ j, e.equivFun z j * F (e j) y := by
    have h := congrArg F (e.equivFun.symm_apply_apply z)
    rw [Module.Basis.equivFun_symm_apply,map_sum] at h
    have hh := DFunLike.congr_fun h y
    simp only [LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul] at hh
    exact hh.symm
  rw [he a c,show (fun t ↦ F (v t) (w t)) =
    (fun t ↦ ∑ j, e.equivFun (v t) j * F (e j) (w t)) by funext t; exact he _ _]
  exact HasValue.sum _ _ _ (fun j ↦
    (hv ((LinearMap.proj j).comp e.equivFun.toLinearMap)).mul (hw (F (e j))))

/-- Evaluation of the matrix character on a fixed vector. -/
theorem VectorValue.apply {f : X → V →ₗ[K] W} {L : V →ₗ[K] W}
    (h : VectorValue χ f L) (z : V) :
    VectorValue χ (fun t ↦ f t z) (L z) :=
  h.linear (LinearMap.applyₗ (R := K) z)

end BMSZ.Homogeneous

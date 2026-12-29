import CombUnipotent.CountingProof.DualExpAdjoint
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-! # The sign of an exponential preserving a nondegenerate form

Apply the duality argument of Orbit.FlagDeterminant to a complex
bilinear form with no chosen real structure. An isometry has squared
determinant one. The exponential of a skew operator is the square
of another such isometry, so its determinant is one.
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open LinearMap

theorem isometry_det_square {U : Type*} [AddCommGroup U] [Module ℂ U]
    [FiniteDimensional ℂ U] {B : LinearMap.BilinForm ℂ U} (hb : B.Nondegenerate)
    (f : U ≃ₗ[ℂ] U) (hf : ∀ x y, B (f x) (f y) = B x y) :
    LinearMap.det f.toLinearMap * LinearMap.det f.toLinearMap = 1 := by
  let d := B.toDual hb
  have hd : f.toLinearMap.dualMap ∘ₗ (d.toLinearMap ∘ₗ f.toLinearMap ∘ₗ d.symm.toLinearMap) =
      LinearMap.id := by
    ext u v
    obtain ⟨x, rfl⟩ := d.surjective u
    simp only [comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
      id_apply, dualMap_apply]
    exact hf x v
  have e := congrArg LinearMap.det hd
  rw [det_comp, det_dualMap, det_conj, det_id] at e
  exact e

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

theorem linearExp_double (X : Module.End ℂ V) :
    (linearExp (X+X)).toLinearMap =
      (linearExp X).toLinearMap.comp (linearExp X).toLinearMap :=
  operator_add (Commute.refl X)

theorem exp_det_one {B : LinearMap.BilinForm ℂ V} (hb : B.Nondegenerate)
    {X : Module.End ℂ V} (hx : B.IsSkewAdjoint X) :
    LinearMap.det (linearExp X).toLinearMap = 1 := by
  let Y := (2 : ℂ)⁻¹ • X
  have hy : B.IsSkewAdjoint Y := B.mem_skewAdjointSubmodule Y |>.mp
    (B.skewAdjointSubmodule.smul_mem _ ((B.mem_skewAdjointSubmodule X).mpr hx))
  have e : X = Y + Y := by
    rw [← two_smul ℂ Y]
    exact (smul_inv_smul₀ (by norm_num : (2 : ℂ) ≠ 0) X).symm
  rw [e, linearExp_double, det_comp]
  exact isometry_det_square hb _ (exp_preserves hy)

end BMSZ.Counting.DualGroup

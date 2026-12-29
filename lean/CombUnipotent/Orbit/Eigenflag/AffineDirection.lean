import CombUnipotent.Orbit.Eigenflag.PolynomialDet
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Reading linear coordinates of a velocity in any basis -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open Module LinearMap

variable {σ : Type*} {E V W U : Type*}
  [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  {e : E ≃ₗ[ℂ] (σ → ℂ)} {S : Set E} {a : σ → TrivSqZeroExt ℂ ℂ}
  {f g : E → ℂ} {t u : TrivSqZeroExt ℂ ℂ}

/-- Read the first-order part of a tuple in the ambient space. -/
def affine_direction (e : E ≃ₗ[ℂ] (σ → ℂ)) (a : σ → TrivSqZeroExt ℂ ℂ) : E :=
  e.symm (fun i ↦ (a i).snd)

theorem affine_direction_injective {b : σ → TrivSqZeroExt ℂ ℂ}
    (ha : ∀ i, (a i).fst = 0) (hb : ∀ i, (b i).fst = 0)
    (h : affine_direction e a = affine_direction e b) : a = b := by
  funext i
  exact TrivSqZeroExt.ext ((ha i).trans (hb i).symm) (congrFun (e.symm.injective h) i)

theorem linear_coordinate_sum [Fintype σ] (l : Dual ℂ (σ → ℂ)) (x : σ → ℂ) :
    ∑ i, x i * l (Pi.basisFun ℂ σ i) = l x := by
  have h := congrArg l ((Pi.basisFun ℂ σ).sum_repr x)
  simpa only [map_sum,map_smul,smul_eq_mul,Pi.basisFun_repr] using h

theorem dual_value.linear [Finite σ] (e : E ≃ₗ[ℂ] (σ → ℂ))
    (ha : ∀ i, (a i).fst = 0) (l : Dual ℂ E) :
    dual_value e a l (0,l (affine_direction e a)) := by
  let _ := Fintype.ofFinite σ
  let d := l ∘ₗ e.symm.toLinearMap
  let c (i : σ) := d (Pi.basisFun ℂ σ i)
  have aux (i : σ) := (dual_value.coord e a i).mul (dual_value.constant e a (c i))
  have h := dual_value.sum aux
  have he : (fun x ↦ ∑ i, e x i * c i) = l := by
    funext x
    exact (linear_coordinate_sum d (e x)).trans (congrArg l (e.symm_apply_apply x))
  rw [he] at h
  refine Eq.mpr (congrArg (dual_value e a l) ?_) h
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_sum]
    change 0 = ∑ i, (a i).fst * c i
    simp only [ha,zero_mul,Finset.sum_const_zero]
  · rw [TrivSqZeroExt.snd_sum]
    change d (fun i ↦ (a i).snd) = ∑ i, ((a i).fst * 0 + (a i).snd * c i)
    simp only [mul_zero,zero_add]
    exact (linear_coordinate_sum d (fun i ↦ (a i).snd)).symm

end BMSZ.Orbit.Eigenflag

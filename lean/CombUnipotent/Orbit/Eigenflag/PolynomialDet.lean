import CombUnipotent.Orbit.Eigenflag.PolynomialValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Sums and determinants on ordinary and dual points -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open Module LinearMap

variable {σ : Type*} {E V W U : Type*}
  [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  {e : E ≃ₗ[ℂ] (σ → ℂ)} {S : Set E} {a : σ → TrivSqZeroExt ℂ ℂ}
  {f g : E → ℂ} {t u : TrivSqZeroExt ℂ ℂ}

theorem dual_value.sub (h : dual_value e a f t) (k : dual_value e a g u) :
    dual_value e a (fun x ↦ f x - g x) (t-u) := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨q,hq,rfl⟩ := k
  exact ⟨p-q,fun x ↦ by rw [map_sub,hp,hq],map_sub _ _ _⟩

theorem dual_value.sum {ι : Type*} [Fintype ι] {F : ι → E → ℂ}
    {v : ι → TrivSqZeroExt ℂ ℂ} (h : ∀ i, dual_value e a (F i) (v i)) :
    dual_value e a (fun x ↦ ∑ i, F i x) (∑ i, v i) := by
  unfold dual_value at h
  choose p hp hq using h
  refine ⟨∑ i, p i,fun x ↦ ?_,?_⟩
  · simp only [map_sum,hp]
  · simp only [map_sum,hq]

/-- The polynomial for the determinant has the determinant
of the dual values as its value in the dual numbers. -/
theorem dual_value.det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : E → Matrix ι ι ℂ} {N : Matrix ι ι (TrivSqZeroExt ℂ ℂ)}
    (h : ∀ i j, dual_value e a (fun x ↦ F x i j) (N i j)) :
    dual_value e a (fun x ↦ (F x).det) N.det := by
  unfold dual_value at h
  choose p hp hq using h
  let M := Matrix.of p
  refine ⟨M.det,fun x ↦ ?_,?_⟩
  · rw [AlgHom.map_det]
    exact congrArg Matrix.det (Matrix.ext fun i j ↦ hp i j x)
  · rw [AlgHom.map_det]
    exact congrArg Matrix.det (Matrix.ext fun i j ↦ hq i j)

end BMSZ.Orbit.Eigenflag

import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Invariant contractions and scalar differentiation -/

namespace BMSZ.Analysis.OpenCell.Reductive
open Finset LinearMap
open scoped Classical

theorem signed_tensor {ι A : Type} [Fintype ι] [Ring A]
    (p : ι → Prop) [DecidablePred p] (u v : ι → A)
    (h : ∀ i, v i = if p i then -(u i) else u i) :
    (∑ i : {j // p j}, u i * u i) - (∑ i : {j // ¬ p j}, u i * u i) = -(∑ i, u i * v i) := by
  have h1 : (∑ i : {j // p j}, u i * v i) =
      -(∑ i : {j // p j}, u i * u i) := by
    calc
      (∑ i : {j // p j}, u i * v i) =
          ∑ i : {j // p j}, -(u i * u i) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [h i.1, ite_eq_left i.property, mul_neg]
      _ = -(∑ i : {j // p j}, u i * u i) := by
        rw [Finset.sum_neg_distrib]
  have h2 : (∑ i : {j // ¬ p j}, u i * v i) =
      (∑ i : {j // ¬ p j}, u i * u i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [h i.1, ite_eq_right i.property]
  rw [← Fintype.sum_subtype_add_sum_subtype p (fun i ↦ u i * v i), h1, h2]
  rw [neg_add, neg_neg, sub_eq_add_neg]

theorem central_tensor {ι X A : Type} [Fintype ι] [AddCommGroup X] [Module ℝ X]
    [Ring A] [Algebra ℝ A] (a b : ι → X) (U W : X → X)
    (h : ∀ F : X →ₗ[ℝ] X →ₗ[ℝ] A, ∑ i, F (U (a i)) (b i) = ∑ i, F (a i) (W (b i)))
    (D : X →ₗ[ℝ] A) (T : A)
    (hu : ∀ x, D (U x) * T = T * D x) (hw : ∀ x, T * D (W x) = D x * T) :
    Commute (∑ i, D (a i) * D (b i)) T := by
  let F : X →ₗ[ℝ] X →ₗ[ℝ] A :=
    LinearMap.mk₂ ℝ (fun x y : X ↦ D x * T * D y)
      (by intros; simp [add_mul])
      (by intros; simp)
      (by intros; simp [mul_add])
      (by intros; simp)
  have hF := h F
  change (∑ i, D (U (a i)) * T * D (b i)) = (∑ i, D (a i) * T * D (W (b i))) at hF
  simp only [hu, mul_assoc, hw] at hF
  change (∑ i, D (a i) * D (b i)) * T = T * (∑ i, D (a i) * D (b i))
  simpa only [Finset.sum_mul, Finset.mul_sum, mul_assoc] using hF.symm

theorem transpose_squares {ι E H : Type} [Fintype ι] [AddCommGroup E] [Module ℂ E]
    [AddCommGroup H] [Module ℂ H] (B : E →ₗ[ℂ] H →ₗ[ℂ] ℂ)
    (D : ι → E → E) (U : ι → H → H)
    (h : ∀ i x y, B x (U i y) = - B (D i x) y) (x : E) (y : H) :
    B x (∑ i, U i (U i y)) = B (∑ i, D i (D i x)) y := by
  simp only [map_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [h i x (U i y), h i (D i x) y, neg_neg]

theorem contrary_derivatives {f g : ℝ → ℂ} {a b : ℂ}
    (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0)
    (h : ∀ t : ℝ, g t = f (-t)) :
    b = -a := by
  have hcomp : HasDerivAt (fun t : ℝ => f (-t)) (-a) 0 := by
    simpa [Function.comp_def] using
      hf.scomp_of_eq 0 (hasDerivAt_id' (0 : ℝ)).neg (by simp)
  have hg_eq : g = fun t : ℝ => f (-t) := funext h
  rw [hg_eq] at hg
  exact hg.unique hcomp

theorem moving_coefficients {ι : Type} [Fintype ι] (u : ι → ℝ → ℝ) (v : ι → ℝ → ℂ)
    (a : ι → ℝ) (b : ι → ℂ)
    (hu : ∀ i, HasDerivAt (u i) (a i) 0)
    (hv : ∀ i, HasDerivAt (v i) (b i) 0) :
    HasDerivAt (fun t ↦ ∑ i, u i t • v i t) ((∑ i, u i 0 • b i) + ∑ i, a i • v i 0) 0 := by
  rw [← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i hi
  exact (hu i).smul (hv i)

end BMSZ.Analysis.OpenCell.Reductive

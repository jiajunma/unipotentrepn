import CombUnipotent.Symmetric.MarkedWordWeights
import CombUnipotent.Symmetric.MarkedMonomialLie
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Coordinate rays and eigenvectors for the diagonal action -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting BMSZ.Counting.Symmetric BMSZ.Counting.Symmetric.Marked
open BMSZ.Counting.Symmetric.Marked.Cartan BMSZ.Counting.Symmetric.Marked.Frame
attribute [local instance 100] LieRing.ofAssociativeRing

theorem monomial_coefficient_deriv {n : ℕ} (w : Fin n → ℤ) (i : Fin n) (f : ℂ → ℂ) (b c : ℂ)
    (hf : HasDerivAt f b 0) (he : ∀ t, f t = monomial w (coordRay i t) * c) :
    b = (w i : ℂ) * c := by
  have hfun : f = fun t : ℂ => monomial w (coordRay i t) * c := funext he
  have h : HasDerivAt f ((w i : ℂ) * c) 0 := by
    rw [hfun]
    exact (monomial_axes_deriv w i).mul_const c
  exact hf.unique h

theorem line_product_action {U : Type} [AddCommGroup U] [Module ℂ U] {G : Type} [Group G]
    (ρ : Representation ℂ G U) (v : U) (g h : G) (c d : ℂ) (hg : ρ g v = c • v)
    (hh : ρ h v = d • v) :
    ρ (g * h) v = (c * d) • v := by
  rw [map_mul, Module.End.mul_apply, hh, map_smul, hg, smul_smul, mul_comm d c]

theorem line_finset_action {n : ℕ} {U : Type} [AddCommGroup U] [Module ℂ U]
    (ρ : Representation ℂ (Fin n → ℂˣ) U) (v : U) (χ : (Fin n → ℂˣ) →* ℂ)
    (z : Fin n → Fin n → ℂˣ) (hz : ∀ i, ρ (z i) v = χ (z i) • v) (s : Finset (Fin n)) :
    ρ (∏ i ∈ s, z i) v = χ (∏ i ∈ s, z i) • v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      simp only [Finset.prod_insert hi, map_mul, Module.End.mul_apply, ih, map_smul,
        hz i, smul_smul]
      rw [mul_comm (χ (∏ j ∈ s, z j)) (χ (z i))]

theorem coordRay_decomposition {n : ℕ} (z : Fin n → ℂˣ) :
    (∏ i, coordRay i (Complex.log (z i : ℂ))) = z := by
  have h (i : Fin n) : diagUnit (Complex.log (z i : ℂ)) = z i := by
    apply Units.ext
    exact Complex.exp_log (z i).ne_zero
  simp only [coordRay, h, Finset.univ_prod_mulSingle]

theorem complex_exp_initial (f : ℂ → ℂ) (u : ℂ) (hd : ∀ t, HasDerivAt f (f t * u) t) (z : ℂ) :
    f z = Complex.exp (z * u) * f 0 := by
  have he : ∀ t, HasDerivAt (fun s : ℂ => f s * Complex.exp (s * -u)) 0 t := by
    intro t
    convert (hd t).mul (((hasDerivAt_id' t).mul_const (-u)).cexp) using 1 <;> ring
  have h := is_const_of_deriv_eq_zero (fun t ↦ (he t).differentiableAt)
    (fun t ↦ (he t).deriv) z 0
  change f z * Complex.exp (z * -u) = f 0 * Complex.exp (0 * -u) at h
  rw [zero_mul, Complex.exp_zero, mul_one, mul_neg, Complex.exp_neg,
    ← div_eq_mul_inv, div_eq_iff (Complex.exp_ne_zero _)] at h
  simpa only [mul_comm] using h

theorem regular_of_eigenvector {n : ℕ} {U : Type} [AddCommGroup U] [Module ℂ U]
    (ρ : Representation ℂ (Fin n → ℂˣ) U) (χ : (Fin n → ℂˣ) →* ℂ) (v : U)
    (hv : ∀ z, ρ z v = χ z • v) (L : Dual ℂ U) (hL : L v = 1)
    (hd : ∀ i, DifferentiableAt ℂ (fun t : ℂ ↦ L (ρ (coordRay i t) v)) 0) :
    RegularAxes χ := by
  intro i
  simpa only [hv, map_smul, smul_eq_mul, hL, mul_one] using hd i

theorem model_reorder_eigen {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (B : Basis (Fin n) ℂ V) (a : S n) (M : IntegralModel B) (i : M.label)
    (z : Fin n → ℂˣ) :
    M.act (diag B z) (M.basis i) = monomial (arrange a ((arrange a).symm (M.weights i))) z • M.basis i := by
  rw [AddEquiv.apply_symm_apply]
  exact M.eigen i z

end BMSZ.Counting.Symmetric.Marked.Cartan

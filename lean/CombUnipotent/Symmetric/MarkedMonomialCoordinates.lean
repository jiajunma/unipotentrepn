import CombUnipotent.Symmetric.MarkedMonomialModel
import CombUnipotent.Symmetric.MarkedDiagonal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Tactic.Ring

/-! # Formulas in complex diagonal coordinates -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting BMSZ.Counting.Symmetric BMSZ.Counting.Symmetric.Marked
open scoped Real

theorem complex_additive_deriv (f : ℂ → ℂ) (u : ℂ) (hm : ∀ z w, f (z + w) = f z * f w)
    (hd : HasDerivAt f u 0) (z : ℂ) :
    HasDerivAt f (f z * u) z := by
  have ha : HasDerivAt f u (z - z) := by simpa using hd
  have hg : (fun t ↦ f z * f (t - z)) = f := by
    funext t
    rw [← hm, add_comm z, sub_add_cancel]
  have h := (ha.comp_sub_const z z).const_mul (f z)
  rw [hg] at h
  exact h

theorem complex_exp_of_deriv (f : ℂ → ℂ) (u : ℂ) (h0 : f 0 = 1)
    (hd : ∀ z, HasDerivAt f (f z * u) z) (z : ℂ) :
    f z = Complex.exp (z * u) := by
  let g : ℂ → ℂ := fun t ↦ f t * Complex.exp (t * -u)
  have he : ∀ t, HasDerivAt g 0 t := by
    intro t
    unfold g
    convert (hd t).mul (((hasDerivAt_id' t).mul_const (-u)).cexp) using 1
    ring
  have h := is_const_of_deriv_eq_zero (fun t ↦ (he t).differentiableAt)
    (fun t ↦ (he t).deriv) z 0
  change f z * Complex.exp (z * -u) = f 0 * Complex.exp (0 * -u) at h
  rw [h0, zero_mul, Complex.exp_zero, one_mul, mul_neg, Complex.exp_neg,
    ← div_eq_mul_inv, div_eq_one_iff_eq (Complex.exp_ne_zero _)] at h
  exact h

theorem integral_of_period (u : ℂ) (h : Complex.exp ((2 * π * Complex.I) * u) = 1) :
    ∃ k : ℤ, u = (k : ℂ) := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
  refine ⟨k, mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_⟩
  rw [mul_comm u]
  exact hk

theorem complex_exp_deriv (u : ℂ) :
    HasDerivAt (fun t : ℂ ↦ Complex.exp (t * u)) u 0 := by
  simpa using ((hasDerivAt_id' (0 : ℂ)).mul_const u).cexp

theorem coordRay_add {n : ℕ} (i : Fin n) (s t : ℂ) :
    coordRay i (s + t) = coordRay i s * coordRay i t := by
  have h : diagUnit (s + t) = diagUnit s * diagUnit t := by
    apply Units.ext
    exact Complex.exp_add s t
  unfold coordRay
  rw [h, Pi.mulSingle_mul]

theorem monomial_axis {n : ℕ} (w : Fin n → ℤ) (i : Fin n) (t : ℂ) :
    monomial w (coordRay i t) = Complex.exp (t * (w i : ℂ)) := by
  change (∏ j, ((coordRay i t j : ℂˣ) : ℂ) ^ w j) = _
  rw [Finset.prod_eq_single i]
  · rw [coordRay, Pi.mulSingle_eq_same, Complex.exp_mul_intCast]
    rfl
  · intro j _ hji
    simp [coordRay, Pi.mulSingle_apply, hji, Ne.symm hji]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

theorem character_axes {n : ℕ} (χ : (Fin n → ℂˣ) →* ℂ) (z : Fin n → ℂˣ) :
    χ z = ∏ i, χ (coordRay i (Complex.log (z i : ℂ))) := by
  have h (i : Fin n) : diagUnit (Complex.log (z i : ℂ)) = z i := by
    apply Units.ext
    exact Complex.exp_log (z i).ne_zero
  unfold coordRay
  rw [← map_prod]
  simp only [h, Finset.univ_prod_mulSingle]

theorem monomial_path {n : ℕ} (w : Fin n → ℤ) (v : Fin n → ℂ) (t : ℂ) :
    monomial w (complexRay v t) = Complex.exp (t * ∑ i, (w i : ℂ) * v i) := by
  change (∏ i, Complex.exp (t * v i) ^ w i) = _
  rw [Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl ?_
  intro i _
  rw [← Complex.exp_mul_intCast]
  congr 1
  ring

theorem monomial_add {n : ℕ} (w : Fin n → ℤ) (b : Fin n → ℤ) :
    monomial (w + b) = monomial w * monomial b := by
  apply MonoidHom.ext
  intro z
  change (∏ i, (z i : ℂ) ^ (w i + b i)) =
    (∏ i, (z i : ℂ) ^ w i) * (∏ i, (z i : ℂ) ^ b i)
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact zpow_add₀ (z i).ne_zero (w i) (b i)

theorem diag_of_basis_action {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (B : Basis (Fin n) ℂ V) (g : V ≃ₗ[ℂ] V) (z : Fin n → ℂˣ) (h : ∀ i, g (B i) = (z i : ℂ) • B i) :
    g = Frame.diag B z := by
  apply B.ext'
  intro i
  exact (h i).trans (Frame.diag_apply B z i).symm

theorem monomial_torus {n : ℕ} (x : Marked n) (u : Bool) (w : Fin n → ℤ) :
    (monomial w).comp (x.torus u).subtype = x.latticeChar u w := by
  apply MonoidHom.ext
  intro z
  rfl

end BMSZ.Counting.Symmetric.Marked.Cartan

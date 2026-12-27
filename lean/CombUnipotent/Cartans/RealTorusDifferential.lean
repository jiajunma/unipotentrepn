import CombUnipotent.Cartans.RealTorusLogarithm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Characters on one-parameter subgroups determined by the differential -/

noncomputable section

namespace BMSZ.Counting.RealTorus
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Lines Complex

theorem exp_curve (u : ℂ) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ exp (x * u)) (exp (t * u) * u) t := by
  simpa using (((hasDerivAt_id' t).ofReal_comp).mul_const u).cexp

/-- The infinitesimal condition on one real ray determines all its values. -/
theorem one_parameter (f : ℝ → ℂ) (u : ℂ)
    (hf : ∀ x y, f (x+y) = f x * f y) (h0 : f 0 = 1)
    (hd : HasDerivAt f u 0) (x : ℝ) : f x = exp (x * u) := by
  have hd' (y : ℝ) : HasDerivAt f (f y * u) y := by
    have h : HasDerivAt f u (y-y) := by simpa using hd
    have hg : (fun z ↦ f y * f (z-y)) = f := by
      funext z
      rw [← hf,add_comm y,sub_add_cancel]
    have hh := (h.comp_sub_const y y).const_mul (f y)
    rwa [hg] at hh
  let g (y : ℝ) := f y * exp (y * -u)
  have he (y : ℝ) : HasDerivAt g 0 y := by
    convert (hd' y).mul (exp_curve (-u) y) using 1
    ring
  have h := is_const_of_deriv_eq_zero (fun y ↦ (he y).differentiableAt)
    (fun y ↦ (he y).deriv) x 0
  change f x * exp (x * -u) = f 0 * exp ((0 : ℝ) * -u) at h
  rw [h0,ofReal_zero,zero_mul,Complex.exp_zero,one_mul,mul_neg,exp_neg,← div_eq_mul_inv,
    div_eq_one_iff_eq (exp_ne_zero _)] at h
  exact h

variable {t s r : ℕ} {A : Type} [Fintype A]

/-- Pair with a doubled, integral-coordinate weight. -/
def pairing (w : Axes t s r A → ℤ) (v : Tangent t s r A) : ℂ :=
  ∑ i, (w i : ℂ) / 2 * v.val i

theorem pairing_add (w : Axes t s r A → ℤ) (u v : Tangent t s r A) :
    pairing w (u+v) = pairing w u + pairing w v := by
  simp [pairing,mul_add,sum_add_distrib]

theorem pairing_sub (w : Axes t s r A → ℤ) (u v : Tangent t s r A) :
    pairing w (u-v) = pairing w u - pairing w v := by
  simp [pairing,mul_sub,sum_sub_distrib]

theorem pairing_smul (w : Axes t s r A → ℤ) (v : Tangent t s r A) (x : ℝ) :
    pairing w (x • v) = (x : ℂ) * pairing w v := by
  unfold pairing
  rw [mul_sum]
  exact sum_congr rfl fun i _ ↦ by simp [Algebra.smul_def,mul_left_comm]

/-- The differential in Definition 4.2 on the actual real diagonal Cartan. -/
def Differential (χ : Diagonal t s r A →* ℂ) (w : Axes t s r A → ℤ) : Prop :=
  ∀ v : Tangent t s r A, HasDerivAt (fun x : ℝ ↦ χ (exponential (x • v))) (pairing w v) 0

theorem differential_iff (χ : Diagonal t s r A →* ℂ) (w : Axes t s r A → ℤ) :
    Differential χ w ↔ ∀ v, χ (exponential v) = exp (pairing w v) := by
  constructor
  · intro h v
    have h' := one_parameter (fun x : ℝ ↦ χ (exponential (x • v))) (pairing w v)
      (fun x y ↦ by rw [add_smul,RealTorus.exp_add,map_mul])
      (by rw [zero_smul,RealTorus.exp_zero,map_one]) (h v) 1
    simpa using h'
  · intro h v
    simp only [h,pairing_smul]
    simpa using exp_curve (pairing w v) 0

end BMSZ.Counting.RealTorus

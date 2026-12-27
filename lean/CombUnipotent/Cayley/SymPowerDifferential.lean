import CombUnipotent.Cayley.SymPowerInfinitesimal
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Basic

/-! # The differential of the symmetric power action -/

noncomputable section

namespace BMSZ.Cayley.St.Binary
open Module LinearMap Module.End Complex MvPolynomial
open scoped Classical ComplexConjugate

variable {n : ℕ}

/-- At zero, differentiate each coefficient of a curve of polynomials.
The finite-dimensional derivative on a string follows by reading off its coordinates. -/
def CoeffDeriv (f : ℂ → Pol) (q : Pol) : Prop :=
  ∀ d, HasDerivAt (fun t ↦ (f t).coeff d) (q.coeff d) 0

theorem CoeffDeriv.add {f g : ℂ → Pol} {p q : Pol}
    (hf : CoeffDeriv f p) (hg : CoeffDeriv g q) :
    CoeffDeriv (fun t ↦ f t + g t) (p + q) := by
  intro d
  simp only [AddMonoidAlgebra.coeff_add,_root_.add_apply]
  exact (hf d).add (hg d)

theorem CoeffDeriv.mul {f g : ℂ → Pol} {p q : Pol}
    (hf : CoeffDeriv f p) (hg : CoeffDeriv g q) :
    CoeffDeriv (fun t ↦ f t * g t) (p * g 0 + f 0 * q) := by
  intro d
  simp only [AddMonoidAlgebra.coeff_add,_root_.add_apply,coeff_mul,← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro m _
  exact (hf m.1).mul (hg m.2)

structure Tangent (g : ℂ → Mat) (A : Mat) : Prop where
  start : g 0 = 1
  velocity : ∀ i j, HasDerivAt (fun t ↦ g t i j) (A i j) 0

variable {g : ℂ → Mat} {A : Mat}

theorem Tangent.column (h : Tangent g A) (i : Fin 2) :
    CoeffDeriv (fun t ↦ Binary.column (g t) i) (Binary.column A i) := by
  intro d
  simp only [Binary.column,AddMonoidAlgebra.coeff_add,_root_.add_apply,AddMonoidAlgebra.coeff_smul,_root_.smul_apply,smul_eq_mul]
  exact ((h.velocity 0 i).mul_const _).add ((h.velocity 1 i).mul_const _)

theorem Tangent.polynomial (h : Tangent g A) (p : Pol) :
    CoeffDeriv (fun t ↦ substitution (g t) p) (vectorField A p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    intro d
    simp only [vectorField_apply,pderiv_C,mul_zero,zero_add,AddMonoidAlgebra.coeff_zero,
      substitution,aeval_C]
    exact hasDerivAt_const _ _
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    have hi : CoeffDeriv (fun t ↦ substitution (g t) (X i)) (vectorField A (X i)) := by
      simp only [substitution_X,vectorField_X]
      exact h.column i
    have hm := hp.mul hi
    rw [h.start,substitution_one] at hm
    simp only [map_mul,vectorField_mul]
    exact hm

theorem differential {m : Sl} (h : Tangent g m.val) (x : Std n) :
    HasDerivAt (fun t ↦ (identify n).symm (action n (g t) (identify n x)))
      ((triple n).hom m x) 0 := by
  have hp := h.polynomial (identify n x).val
  rw [← infinitesimal] at hp
  apply hasDerivAt_pi.mpr
  intro j
  have hj := (hp (powers j)).const_mul (j.val.factorial : ℂ)
  have he : read n (identify n ((triple n).hom m x)) = (triple n).hom m x :=
    (identify n).symm_apply_apply _
  rw [← he]
  exact hj

/-- Differentiating any SL₂ curve through the identity gives the existing Lie action. -/
theorem sym_deriv (γ : ℂ → SLTwo) (m : Sl) (h : Tangent (fun t ↦ (γ t).val) m.val)
    (x : Std n) :
    HasDerivAt (fun t ↦ (identify n).symm (sym n (γ t) (identify n x)))
      ((triple n).hom m x) 0 := differential h x

end BMSZ.Cayley.St.Binary

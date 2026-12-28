import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-! # The Fischer pairing on an arbitrary finite set of coordinates -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer
variable {ι : Type} [Fintype ι]

def weight (m : ι →₀ ℕ) : ℕ := ∏ j, (m j).factorial

theorem weight_pos (m : ι →₀ ℕ) : 0 < weight m :=
  Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _

theorem weight_next (m : ι →₀ ℕ) (i : ι) :
    weight (m + Finsupp.single i 1) = (m i + 1) * weight m := by
  unfold weight
  have hi := Finset.mem_univ i
  rw [← Finset.mul_prod_erase _ _ hi,← Finset.mul_prod_erase _ (fun j ↦ (m j).factorial) hi,
    add_apply,Finsupp.single_eq_same,Nat.factorial_succ,mul_assoc]
  congr 2
  refine Finset.prod_congr rfl (fun j hj ↦ ?_)
  rw [add_apply,Finsupp.single_eq_of_ne (Finset.mem_erase.mp hj).1,add_zero]

def pairing (p q : MvPolynomial ι ℂ) : ℂ :=
  ∑ m ∈ q.support, p.coeff m * conj (q.coeff m) * weight m

theorem add_left (p q w : MvPolynomial ι ℂ) :
    pairing (p + q) w = pairing p w + pairing q w := by
  simp [pairing,add_mul,Finset.sum_add_distrib]

theorem smul_left (p q : MvPolynomial ι ℂ) (c : ℂ) :
    pairing (c • p) q = c * pairing p q := by
  simp [pairing,smul_eq_mul,mul_assoc,Finset.mul_sum]

theorem zero_left (p : MvPolynomial ι ℂ) : pairing 0 p = 0 := by simp [pairing]

end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral

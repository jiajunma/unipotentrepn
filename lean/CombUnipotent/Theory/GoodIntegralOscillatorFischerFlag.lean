import CombUnipotent.Theory.GoodIntegralOscillatorFischerLine

/-! # Sorting the products of nested relative invariants -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer
variable {ι : Type} [Fintype ι]

/-- Products of the rank-one through rank-n principal polynomials.
The constant polynomial has rank zero. -/
inductive Flag (φ : ℕ → Poly ι) : ℕ → Poly ι → Prop where
  | unit {n} : Flag φ n 1
  | mul {j n p} : 0 < j → j ≤ n → Flag φ j p → Flag φ n (φ j * p)

namespace Flag
variable {φ : ℕ → Poly ι} {n j N : ℕ} {p : Poly ι}

omit [Fintype ι] in
theorem mono (hp : Flag φ n p) (hn : n ≤ N) : Flag φ N p := by
  cases hp with
  | unit => exact .unit
  | mul hj he hp => exact .mul hj (he.trans hn) hp

omit [Fintype ι] in
theorem insert (hp : Flag φ n p) (hj : 0 < j) (hn : j ≤ n) :
    Flag φ n (φ j * p) := by
  induction hp with
  | unit => exact .mul hj hn .unit
  | @mul k n p hk he hp ih =>
    by_cases e : j ≤ k
    · rw [mul_left_comm]
      exact .mul hk he (ih e)
    exact .mul hj hn (.mul hk (le_of_not_ge e) hp)

omit [Fintype ι] in
theorem partial_zero (hp : Flag φ n p) {a : ι}
    (hz : ∀ j, 0 < j → j ≤ n → pderiv a (φ j) = 0) : pderiv a p = 0 := by
  induction hp with
  | unit => exact pderiv_one
  | @mul j n p hj he hp ih =>
    rw [pderiv_mul,hz _ hj he,ih (fun i hi hh ↦ hz i hi (hh.trans he)),zero_mul,mul_zero,zero_add]

omit [Fintype ι] in
theorem ne (hp : Flag φ n p) (h : ∀ j, j ≤ n → φ j ≠ 0) : p ≠ 0 := by
  induction hp with
  | unit => exact one_ne_zero
  | @mul j n p hj he hp ih =>
    exact mul_ne_zero (h _ he) (ih (fun i hi ↦ h i (hi.trans he)))

end Flag
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral

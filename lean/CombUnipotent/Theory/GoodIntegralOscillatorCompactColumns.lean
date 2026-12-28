import CombUnipotent.Theory.GoodIntegralOscillatorCompactWeight

/-! # Adding a column by a normalized principal Pfaffian -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Skew.Compact
open Pf

variable {n : ℕ} {x y : Fin n → ℤ} {p q : Poly (Slot (Fin n))}

def column (n j : ℕ) (a : Fin n) : ℤ := if a.val < j then 1 else 0

variable {j : ℕ} (hj : j ≤ n)

theorem flag_mul (hp : Flag (principalPfaffian n) n p) (hj : j ≤ n) :
    Flag (principalPfaffian n) n (principalPfaffian n j * p) := by
  rcases Nat.eq_zero_or_pos j with he|he
  · rw [he,Pf.unit,one_mul]
    exact hp
  exact hp.insert he hj

include hj in
theorem of_column : Model (principalPfaffian n j) (column n j) := by
  have h := normalized hj
  constructor
  · simpa only [mul_one] using flag_mul (p := 1) .unit hj
  · intro r t he hn
    by_cases ht : head j t.1
    · exact h.fixed _ _ (lt_of_le_of_lt (Fin.le_def.mp he) ht) ht hn
    exact outside h.support _ _ ht
  intro r
  have he := (h.highest (lower j)).weight r
  by_cases e : r.1.val < j <;> simpa [column,head,e] using he

theorem Model.extend (h : Model p x) (hj : j ≤ n) :
    Model (principalPfaffian n j * p) (column n j + x) :=
  (of_column hj).mul h (flag_mul h.flag hj)

end Skew.Compact
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral

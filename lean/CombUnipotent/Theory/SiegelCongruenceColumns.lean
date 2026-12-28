import CombUnipotent.Theory.SiegelCongruenceWeight

/-! # Multiplying by a leading principal minor -/

noncomputable section

namespace BMSZ.Theory.SiegelCongruence
open MvPolynomial
open scoped Classical ComplexConjugate
open GoodIntegral.OscillatorChoice.Rallis
open Fischer
open Fischer.Skew (basic opposite_basic opposite_plus field_basic field_plus
  row field_row opposite_row Entries Joint score score_single score_add
  Lead lead cut exclusion detected advance degree degree_eq scalar combine)
open SiegelSymmetric
open SiegelJacobi (entry entry_diag entry_swap minor minor_eq minors)
open Skew.Compact (column Adjacent liftWeight under recover strip shift_exists)

variable {n : ℕ} {x y : Fin n → ℤ} {p q : Poly (Slot (Fin n))}

theorem empty_minor (n : ℕ) : minor n 0 = 1 := by
  rw [minor_eq (Nat.zero_le n),Matrix.det_isEmpty]

variable {j : ℕ} (hj : j ≤ n)

theorem flag_mul (hp : Flag (minor n) n p) (hj : j ≤ n) :
    Flag (minor n) n (minor n j * p) := by
  rcases Nat.eq_zero_or_pos j with he|he
  · rw [he,empty_minor,one_mul]
    exact hp
  exact hp.insert he hj

include hj in
theorem of_column : Model (minor n j) (column n j) := by
  rcases Nat.eq_zero_or_pos j with he|he
  · have hh : column n 0 = 0 := by ext; simp [column]
    rw [he,empty_minor,hh]
    exact Model.unit
  have h := (minors n).relative j he hj
  constructor
  · simpa only [mul_one] using flag_mul (p := 1) .unit hj
  · intro r t he hn
    by_cases ht : head j t
    · exact h.fixed _ _ (lt_of_le_of_lt (Fin.le_def.mp he) ht) ht hn
    exact outside h.support _ _ ht
  intro r
  have he := (h.highest (lower j)).weight r
  by_cases e : r.val < j <;> simpa [column,head,e] using he

theorem Model.extend (h : Model p x) (hj : j ≤ n) :
    Model (minor n j * p) (column n j + x) :=
  (of_column hj).mul h (flag_mul h.flag hj)

end BMSZ.Theory.SiegelCongruence

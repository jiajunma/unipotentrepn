import CombUnipotent.Theory.SiegelLengthNumbers

/-! # A diagonal cut through the Lee–Zhu weight lattice -/

noncomputable section

namespace BMSZ.Theory.SiegelBarrier
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelLength

variable {n a t : ℕ} {x y : Fin n → ℤ}

/-- At the unitary axis shift the highest weight by the half sum.
The coordinates have the common parity of $(n+\alpha+1)/2$. -/
structure Weight (a : ℕ) (x : Fin n → ℤ) : Prop where
  order : Antitone x
  parity : ∀ i, x i % 2 = a % 2

/-- Number of allowed scalar weights. -/
def count (n a : ℕ) := if a % 2 = 1 then n / 2 + 1 else (n + 1) / 2 + 1

def value (a r : ℕ) := 2*r + a%2

theorem endpoint (n a : ℕ) :
    n ≤ value a (count n a - 1) ∧ value a (count n a - 1) ≤ n+1 := by
  unfold value count
  split <;> omega

/-- At this scalar, every coordinate above the scalar occurs strictly
before it, and every coordinate below occurs at most one place before it. -/
structure Cut (t : ℕ) (x : Fin n → ℤ) : Prop where
  left : ∀ i, (t:ℤ) < x i → i.val < t
  right : ∀ i, x i < t → t ≤ i.val + 1

theorem cut (hx : Weight a x) : ∃ r < count n a, Cut (value a r) x := by
  let f := fun r ↦ ∀ i : Fin n, i.val = value a r → x i ≤ value a r
  have he := endpoint n a
  have hb : f (count n a - 1) := by
    intro i hi
    omega
  have h : ∃ r, f r := ⟨_,hb⟩
  let r := Nat.find h
  have hr : r ≤ count n a - 1 := Nat.find_min' h hb
  have hl : 0 < count n a := by unfold count; split <;> omega
  have ht : value a r ≤ n+1 := by unfold value at *; omega
  refine ⟨r,by omega,?_⟩
  constructor
  · intro i hi
    by_contra! hne
    let j : Fin n := ⟨value a r,by omega⟩
    have hp : x j ≤ value a r := Nat.find_spec h j rfl
    have hu := hx.order (show j ≤ i from hne)
    omega
  intro i hi
  by_contra! hne
  have h0 : 0 < r := by unfold value at hne; omega
  have hv : value a (r-1) + 2 = value a r := by unfold value; omega
  have hf : ¬ f (r-1) := Nat.find_min h (show r-1 < r by omega)
  apply hf
  intro j hj
  have hu := hx.order (show i ≤ j from Fin.le_iff_val_le_val.mpr (by omega))
  have hp := hx.parity j
  have hp' : value a r % 2 = a % 2 := by unfold value; omega
  omega

end BMSZ.Theory.SiegelBarrier

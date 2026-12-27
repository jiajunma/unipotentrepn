import CombUnipotent.CrossAction.CanonicalCorrection

/-! # The canonical column algorithm and its correctness -/

noncomputable section

namespace BMSZ.Counting.CrossAction
open Module Finset
open scoped Classical TensorProduct LaurentPolynomial

namespace Canonical

variable {A : Type} [Fintype A]
namespace Table
variable (b : Table A)

/-- Correct all equal-length coefficients together, from the highest
remaining length to zero. -/
def solve : ℕ → (A → Ring) → (A → Ring)
  | 0,x => x
  | n+1,x => solve n (x + b.correction n x)

theorem fixed (hi : Function.Involutive b.bar) (n : ℕ) (x : A → Ring)
    (hx : b.Above n x) : b.bar (b.solve n x) = b.solve n x := by
  induction n generalizing x with
  | zero => exact sub_eq_zero.mp (funext fun i ↦ hx i (Nat.zero_le _))
  | succ n ih => exact ih _ (b.step hi n x hx)

theorem remainder (n : ℕ) (x : A → Ring) (i : A) :
    Negative (b.solve n x i - x i) := by
  induction n generalizing x with
  | zero => rw [solve,sub_self]; exact Negative.zero
  | succ n ih =>
    rw [solve]
    have hn := (ih (x + b.correction n x)).add (b.correction_negative n x i)
    simp only [Pi.add_apply,← sub_sub,sub_add_cancel] at hn
    exact hn

def seed (i j : A) : Ring := if i = j then 1 else 0

def column (i : A) := b.solve ((Finset.univ.sup b.rank) + 1) (seed i)

theorem lifts (hi : Function.Involutive b.bar) (i : A) : b.Lift i (b.column i) := by
  refine ⟨b.fixed hi _ _ ?_,fun j ↦ b.remainder _ (seed i) j⟩
  intro j hj
  exact (Nat.not_succ_le_self _ (le_trans hj (Finset.le_sup (f := b.rank) (mem_univ j)))).elim

theorem exists_unique (hi : Function.Involutive b.bar) (i : A) : ∃! x, b.Lift i x :=
  ⟨b.column i,b.lifts hi i,fun _ h ↦ b.unique h (b.lifts hi i)⟩

end Table

end Canonical

end BMSZ.Counting.CrossAction

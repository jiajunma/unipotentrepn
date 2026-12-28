import CombUnipotent.Theory.SiegelSymCasimirArrow

/-! # Conjugate labels and the reverse derivative -/

noncomputable section

namespace BMSZ.Theory.SiegelSymCasimir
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
open SiegelCongruence
open Skew.Compact.Casimir (sum_fields field_zero bracket roots root_sum)

variable {n : ℕ} {x y : Fin n → ℤ} {p q : Poly (Slot (Fin n))}

def mirror (x : Fin n → ℤ) (i : Fin n) : ℤ := 0 - x i.rev

theorem twice (x : Fin n → ℤ) : mirror (mirror x) = x := by
  funext i
  simp [mirror]

theorem order (h : Antitone x) : Antitone (mirror x) := by
  intro i j he
  exact sub_le_sub_left (h (Fin.rev_le_rev.mpr he)) _

variable {i : Fin n} (h : Adjacent x y i)

include h

theorem reversed : Adjacent (mirror y) (mirror x) i.rev := by
  refine ⟨order h.high,order h.low,?_,?_⟩
  · rw [mirror,mirror,Fin.rev_rev,h.move]
    ring
  intro j hj
  have he : j.rev ≠ i := fun e ↦ hj (by rw [← e,Fin.rev_rev])
  rw [mirror,mirror,h.same _ he]

theorem wall (b : ℤ) :
    2*mirror y i.rev + ((n:ℤ)+1-b) - i.rev.val = -(2*x i + b - i.val) := by
  rw [mirror,Fin.rev_rev,h.move,Fin.val_rev]
  omega

theorem arrows {b : ℤ} (he : 2*x i + b - i.val ≠ 0) :
    Arrow b x y i ∧ Arrow ((n:ℤ)+1-b) (mirror y) (mirror x) i.rev :=
  ⟨arrow h he,arrow (reversed h) (by rw [wall h]; exact neg_ne_zero.mpr he)⟩

end BMSZ.Theory.SiegelSymCasimir

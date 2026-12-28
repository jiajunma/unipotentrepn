import CombUnipotent.Theory.SiegelSymCasimirRaw

/-! # The exact wall in zero-based indices -/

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

theorem value_split (x : Fin n → ℤ) :
    value x = (∑ i, (2*x i)^2) + 2 * roots x := by
  simp [value,part,Finset.sum_add_distrib,roots,Finset.mul_sum,mul_ite]

variable {i : Fin n} (h : Adjacent x y i)
include h

theorem gap (a : ℤ) :
    value (liftWeight y a) - value (liftWeight x a) =
      4 * (2*x i + 2*a - i.val) + 2 * ((n:ℤ) + 1) := by
  rw [value_split,value_split,root_sum,root_sum,add_sub_add_comm,← mul_sub,
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  simp only [liftWeight]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj ↦ by
    rw [h.same _ hj,sub_self])]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj ↦ by
    rw [h.same _ hj,sub_self])]
  rw [h.move]
  ring

omit h in
def shift (n : ℕ) (b a : ℤ) : ℤ := 4*(b-2*a)-2*((n:ℤ)+1)

theorem coefficient (b a : ℤ) :
    value (liftWeight y a) - value (liftWeight x a) + shift n b a =
      4 * (2*x i + b - i.val) := by
  rw [gap h,shift]
  ring

end BMSZ.Theory.SiegelSymCasimir

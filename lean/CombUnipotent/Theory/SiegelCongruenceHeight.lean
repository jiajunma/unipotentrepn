import CombUnipotent.Theory.SiegelCongruenceSelect

/-! # Height descent for the raising operators -/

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

variable {n : ℕ}

variable {U : Submodule ℂ (Poly (Slot (Fin n)))} {p : Poly (Slot (Fin n))} {m : Exponents (Fin n)}

def height (m : Exponents (Fin n)) := ∑ i : Fin n, i.val * degree m i

theorem height_add (m d : Exponents (Fin n)) : height (m+d) = height m + height d := by
  rw [height,height,height,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [degree,add_apply,Finset.sum_add_distrib]
  rw [add_add_add_comm,mul_add]

theorem height_single (i j : Fin n) :
    height (Finsupp.single (i,j) 1) = i.val + j.val := by
  simp [height,degree,Finsupp.single_apply,ite_and,Finset.sum_ite_irrel,mul_add,
    mul_ite,Finset.sum_add_distrib]

theorem JointWeight.height_eq (h : JointWeight p m) {d : Exponents (Fin n)}
    (hd : p.coeff d ≠ 0) : height d = height m := by
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.cast_injective (R := ℂ) (degree_eq hd (h i))]

theorem JointWeight.descent (h : JointWeight p m) {i j : Slot (Fin n)}
    (hi : i.1.val + i.2.val < j.1.val + j.2.val)
    {d : Exponents (Fin n)} (hd : (pderiv j p * X i).coeff d ≠ 0) :
    height d < height m := by
  have hn : d i ≠ 0 := by
    by_contra hh
    apply hd
    simp [coeff_mul_X',hh,Finsupp.mem_support_iff]
  obtain ⟨r,rfl⟩ := Skew.cut hn
  rw [coeff_mul_X,detected] at hd
  rw [← h.height_eq hd,height_add,height_add,height_single,height_single]
  omega

end BMSZ.Theory.SiegelCongruence

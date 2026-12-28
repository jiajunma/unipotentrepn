import CombUnipotent.Theory.SiegelSymCasimirLeibniz

/-! # Diagonal coordinate and the quadratic vector field -/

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

def edge (i : Fin n) := entry i i

def quadratic (i : Fin n) (p : Poly (Slot (Fin n))) :=
  ∑ r, ∑ s, entry i r * entry i s * pderiv (r,s) p

theorem raw_entry (i : Fin n) : raw (edge i) = (2 * (n+1)) * edge i := by
  have he (r t : Fin n) :
      field (row r t) (field (row t r) (edge i)) =
        if r = i then (2 * edge i + (if t = i then 2 * edge i else 0)) else 0 := by
    rw [edge,SiegelJacobi.row_entry]
    by_cases hr : r = i
    · subst r
      by_cases ht : t = i
      · subst t
        simp [sum_fields,SiegelJacobi.row_entry,two_mul]
      simp [sum_fields,SiegelJacobi.row_entry,ht,Ne.symm ht,two_mul]
    simp [hr,Ne.symm hr,field_zero]
  simp only [raw,he]
  rw [Finset.sum_comm]
  simp [Finset.sum_add_distrib,nsmul_eq_mul]
  ring

theorem sym_row (hp : Symmetric p) (i j : Fin n) :
    field (row i j) p = ∑ s, 2 * entry i s * pderiv (j,s) p := by
  rw [field_row,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  have he : 2 * entry i s = X (i,s) + X (s,i) := by
    rw [entry,← mul_assoc,← map_ofNat C 2,← map_mul,mul_inv_cancel₀ two_ne_zero,map_one,one_mul]
  rw [he,hp j s]
  ring

theorem mixed_entry (hp : Symmetric p) (i : Fin n) :
    mixed (edge i) p = 4 * quadratic i p := by
  simp only [mixed,edge,SiegelJacobi.row_entry,add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp only [sym_row hp,quadratic,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  rw [entry_swap r i]
  ring

end BMSZ.Theory.SiegelSymCasimir

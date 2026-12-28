import CombUnipotent.Theory.SiegelJacobiCramer

/-! # Coordinates on the complex symmetric matrices -/

noncomputable section

namespace BMSZ.Theory.SiegelJacobi
open MvPolynomial
open scoped Classical ComplexConjugate
open GoodIntegral.OscillatorChoice.Rallis
open Fischer
open Fischer.Skew (basic opposite_basic opposite_plus field_basic field_plus
  row field_row opposite_row Entries Joint score score_single score_add
  Lead lead cut exclusion detected advance degree degree_eq scalar combine)
open SiegelSymmetric Matrix

variable {ι : Type}

def entry (i j : ι) : Entries ι := C ((2:ℂ)⁻¹) * (X (i,j) + X (j,i))

theorem entry_swap (i j : ι) : entry i j = entry j i := by
  rw [entry,entry,add_comm]

theorem entry_diag (i : ι) : entry i i = X (i,i) := by
  rw [entry,← two_mul,← map_ofNat C 2,← mul_assoc,← map_mul,inv_mul_cancel₀ two_ne_zero,
    map_one,one_mul]

theorem entry_sym (k l : ι) : Symmetric (entry k l) := by
  intro i j
  simp only [entry,pderiv_mul,pderiv_C,zero_mul,zero_add,map_add,pderiv_X,
    Pi.single_apply,Prod.mk.injEq]
  simp only [and_comm (a := l = i),and_comm (a := k = i)]
  rw [add_comm]

theorem entry_zero (i j k l : ι) (hk : k ≠ i) (hl : l ≠ i) :
    pderiv (i,j) (entry k l) = 0 := by
  simp [entry,pderiv_X,hk,hl]

variable [Fintype ι]

theorem row_X (i j k l : ι) :
    field (row i j) (X (k,l)) =
      (if k = j then X (i,l) else 0) + (if l = j then X (k,i) else 0) := by
  rw [field_row]
  by_cases h : k = j <;> by_cases g : l = j <;>
    simp [pderiv_X,Pi.single_apply,h,g]

theorem row_entry (i j k l : ι) :
    field (row i j) (entry k l) =
      (if k = j then entry i l else 0) + (if l = j then entry k i else 0) := by
  have hc : field (row i j) (C ((2:ℂ)⁻¹)) = 0 := by simp [field]
  have hm (p q : Entries ι) : field (row i j) (p+q) =
      field (row i j) p + field (row i j) q := map_add (first _) p q
  rw [entry,field_product,hc,zero_mul,zero_add,hm,row_X,row_X]
  simp only [entry]
  split <;> split <;> ring

end BMSZ.Theory.SiegelJacobi

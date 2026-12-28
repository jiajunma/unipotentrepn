import CombUnipotent.Theory.SiegelSymmetricField

/-! # Excluding the off-diagonal variables at a maximal diagonal monomial -/

noncomputable section

namespace BMSZ.Theory.SiegelSymmetric
open MvPolynomial
open scoped Classical ComplexConjugate
open GoodIntegral.OscillatorChoice.Rallis
open Fischer
open Fischer.Skew (basic opposite_basic opposite_plus field_basic field_plus
  row field_row opposite_row Entries Joint score score_single score_add
  Lead lead cut exclusion detected advance degree degree_eq scalar combine)

variable {ι : Type} [Fintype ι]

variable {p : Entries ι} {m d : Exponents ι} {i j : ι}

theorem pivot (hm : Lead Pivot p m) (hd : score Pivot m < score Pivot d)
    (hs : Symmetric p) (i j : ι) :
    (field (row i j) p).coeff d = 2 * (pderiv (i,j) p * X (i,i)).coeff d := by
  rw [field_row]
  simp only [AddMonoidAlgebra.coeff_add,add_apply,coeff_sum]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun k _ hk ↦
    exclusion hm hd (show ¬ Pivot (i,k) from Ne.symm hk) _)]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun k _ hk ↦
    exclusion hm hd (show ¬ Pivot (k,i) from hk) _)]
  rw [hs j i,two_mul]

theorem excludes (hm : Lead Pivot p m) (hs : Symmetric p) (hne : i ≠ j)
    (h : field (row i j) p = 0) : m (i,j) = 0 ∧ m (j,i) = 0 := by
  have he {a : Slot ι} (ha : ¬ Pivot a) (ht : pderiv a p = pderiv (i,j) p) :
      m a = 0 := by
    by_contra hn
    obtain ⟨b,rfl⟩ := cut hn
    have e := pivot hm (advance ha (show Pivot (i,i) from rfl) b) hs i j
    rw [h,coeff_mul_X,← ht] at e
    exact mul_ne_zero two_ne_zero ((detected p b a).mpr hm.1) e.symm
  exact ⟨he hne rfl,he hne.symm (hs j i)⟩

end BMSZ.Theory.SiegelSymmetric

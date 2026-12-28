import CombUnipotent.Theory.GoodIntegralOscillatorSkewPrincipal

/-! # Fischer polarizations for symmetric matrix entries -/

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

abbrev Slot (ι : Type) := ι × ι
abbrev Exponents (ι : Type) := Slot ι →₀ ℕ
abbrev diagonal (i : ι) : Slot ι := (i,i)
def Pivot (u : Slot ι) := u.1 = u.2

/-- Functions of the symmetric part of a matrix. -/
def Symmetric (p : Entries ι) := ∀ i j : ι, pderiv (i,j) p = pderiv (j,i) p

def difference (a c : ι) := basic a a + basic c c - (basic a c + basic c a)

omit [Fintype ι] in
theorem opposite_difference (a c : ι) : opposite (difference a c) = difference a c := by
  have hs (A B : ι → ι → ℂ) : opposite (A-B) = opposite A - opposite B := by
    funext i j
    simp [opposite]
  rw [difference,hs,opposite_plus,opposite_plus,opposite_basic,opposite_basic,
    opposite_basic,opposite_basic,add_comm (basic c a)]

theorem field_difference (a c : ι) (p : Poly ι) :
    field (difference a c) p = (pderiv a p - pderiv c p) * (X a - X c) := by
  have hs (A B : ι → ι → ℂ) : field (A-B) p = field A p - field B p := by
    simp only [field,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]
  rw [difference,hs,field_plus,field_plus,field_basic,field_basic,field_basic,field_basic]
  ring

theorem symmetric {f p w : Entries ι} (h : Joint f p w)
    (hp : Symmetric p) (hf : Symmetric f) : Symmetric w := by
  intro i j
  by_cases he : i = j
  · rw [he]
  have hv : field (difference (i,j) (j,i)) f = 0 := by
    rw [field_difference,hf i j,sub_self,zero_mul]
  have ht := h.zero (A := difference (i,j) (j,i))
    (by rw [field_difference,hp i j,sub_self,zero_mul]) hv
    (by rw [opposite_difference]; exact hv)
  rw [field_difference] at ht
  apply sub_eq_zero.mp
  exact (mul_eq_zero.mp ht).resolve_right
    (sub_ne_zero.mpr (X_injective.ne (fun h ↦ he (congrArg Prod.fst h))))

end BMSZ.Theory.SiegelSymmetric

import CombUnipotent.Theory.GoodIntegralOscillatorSkewField

/-! # Row replacement on alternating tensors -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Skew

variable {ι : Type} [Fintype ι]

abbrev Entries (ι : Type) := Poly (ι × ι)

def row (r t : ι) :=
  (∑ j : ι, basic (r,j) (t,j)) + ∑ j : ι, basic (j,r) (j,t)

theorem opposite_row (r t : ι) : opposite (row r t) = row t r := by
  simp only [row,opposite_plus,opposite_sum,opposite_basic]

theorem field_row (r t : ι) (p : Entries ι) :
    field (row r t) p =
      (∑ j, pderiv (t,j) p * X (r,j)) + ∑ j, pderiv (j,t) p * X (j,r) := by
  simp only [row,field_plus,field_sum,field_basic]

def Alternating (p : Entries ι) :=
  ∀ i j : ι, pderiv (i,j) p + pderiv (j,i) p = 0

omit [Fintype ι] in
theorem Alternating.diagonal {p : Entries ι} (h : Alternating p) (i : ι) :
    pderiv (i,i) p = 0 := by
  have he := h i i
  rw [← two_smul ℂ] at he
  exact (smul_eq_zero.mp he).resolve_left two_ne_zero

def paired (i j : ι) := basic (i,i) (i,j) + basic (i,i) (j,i)

theorem field_paired (i j : ι) (p : Entries ι) :
    field (paired i j) p = (pderiv (i,j) p + pderiv (j,i) p) * X (i,i) := by
  rw [paired,field_plus,field_basic,field_basic,add_mul]

theorem paired_opposite {p : Entries ι} (h : Alternating p) (i j : ι) :
    field (opposite (paired i j)) p = 0 := by
  rw [paired,opposite_plus,opposite_basic,opposite_basic,field_plus,field_basic,field_basic,
    h.diagonal,zero_mul,zero_mul,add_zero]

end Skew
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral

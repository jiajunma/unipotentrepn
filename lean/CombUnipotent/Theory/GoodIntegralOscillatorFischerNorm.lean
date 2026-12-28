import CombUnipotent.Theory.GoodIntegralOscillatorFischerForm

/-! # Positivity and symmetry of the polynomial pairing -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer
variable {ι : Type} [Fintype ι]

variable (p q v : MvPolynomial ι ℂ)

theorem on_superset {S : Finset (ι →₀ ℕ)} (h : q.support ⊆ S) :
    pairing p q = ∑ m ∈ S, p.coeff m * conj (q.coeff m) * weight m := by
  apply Finset.sum_subset h
  intro m _ hm
  have hz := not_ne_iff.mp (mt mem_support_iff.mpr hm)
  rw [hz,map_zero,mul_zero,zero_mul]

theorem star (p q : MvPolynomial ι ℂ) : conj (pairing p q) = pairing q p := by
  rw [on_superset p q (Finset.subset_union_left (s₂ := p.support)),
    on_superset q p (Finset.subset_union_right (s₁ := q.support)),map_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [map_mul,map_mul,map_natCast,starRingEnd_self_apply,mul_comm (conj _)]

theorem add_right : pairing p (q+v) = pairing p q + pairing p v := by
  rw [← star,add_left,map_add,star,star]

theorem smul_right (c : ℂ) : pairing p (c • q) = conj c * pairing p q := by
  rw [← star,smul_left,map_mul,star]

theorem zero_right : pairing p 0 = 0 := by rw [← star,zero_left,map_zero]

theorem positive {p : MvPolynomial ι ℂ} (hp : p ≠ 0) :
    0 < (pairing p p).re := by
  rw [pairing,Complex.re_sum]
  apply Finset.sum_pos _ (Finset.ne_empty_iff_nonempty.mp (mt support_eq_empty.mp hp))
  intro d hd
  rw [Complex.mul_conj,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.natCast_re]
  exact mul_pos (Complex.normSq_pos.mpr (mem_support_iff.mp hd))
    (Nat.cast_pos.mpr (weight_pos d))

theorem real : ((pairing p p).re : ℂ) = pairing p p := by
  have he := congrArg Complex.im (star p p)
  rw [Complex.conj_im] at he
  apply Complex.ext
  · exact Complex.ofReal_re _
  rw [Complex.ofReal_im]
  exact (neg_eq_self.mp he).symm

theorem nonzero {p : MvPolynomial ι ℂ} (hp : p ≠ 0) : pairing p p ≠ 0 := by
  intro h
  have he := positive hp
  rw [h,Complex.zero_re] at he
  exact lt_irrefl _ he

end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral

import CombUnipotent.Theory.GoodIntegralOscillatorSkewHighest

/-! # Multiplicity one by cancellation of the principal monomial -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Skew

variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
theorem scalar (p : Poly ι) (i : ι) (c : ℂ) :
    pderiv i (c • p) = c • pderiv i p := by
  rw [smul_eq_C_mul,pderiv_C_mul,C_mul']

theorem combine (p q : Poly ι) (c : ℂ) (A : ι → ι → ℂ) :
    field A (q - c • p) = field A q - c • field A p := by
  simp only [field,Finset.smul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sub,scalar,sub_mul,smul_mul_assoc,smul_sub,smul_comm c]

variable [LinearOrder ι] {p q : Poly (Slot ι)} {χ : Point ι → ℂ}
  (h : Highest p χ) (g : Highest q χ)

include h g in
theorem subtract (c : ℂ) : Highest (q - c • p) χ := by
  constructor
  · intro i j
    rw [map_sub,map_sub,scalar,scalar,sub_add_sub_comm,← smul_add,h.skew,g.skew,
      smul_zero,sub_zero]
  · intro r t he
    rw [combine,h.raise _ _ he,g.raise _ _ he,smul_zero,sub_zero]
  intro r
  rw [combine,h.weight,g.weight,smul_sub,smul_comm c]

include h g in
theorem unique (hp : p ≠ 0) : ∃ c : ℂ, q = c • p := by
  obtain ⟨m,hm⟩ := lead Pivot hp
  let c := q.coeff m / p.coeff m
  refine ⟨c,sub_eq_zero.mp ?_⟩
  by_contra hn
  obtain ⟨d,hd⟩ := lead Pivot hn
  have he := same_lead h hm (subtract h g c) hd
  apply hd.1
  rw [← he,smul_eq_C_mul]
  simp [c,div_mul_cancel₀ _ hm.1]

end Skew
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral

import CombUnipotent.Theory.GoodIntegralOscillatorFischerFlag

/-! # Strict positivity in the Fischer test of Sahi's Appendix -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer
variable {ι : Type} [Fintype ι]

/-- The compact multiplicity-one input on the successive smaller ranks.
No derivative between two distinct compact types occurs here. -/
structure Principal (φ : ℕ → Poly ι) (N : ℕ) : Prop where
  ne : ∀ j, j ≤ N → φ j ≠ 0
  lines : ∀ j, 0 < j → j ≤ N → ∀ p, Flag φ j p → UniqueLine (φ j) p

variable {φ : ℕ → Poly ι} {N n i : ℕ} {a : ι} (H : Principal φ N)

theorem descend {p q f : Poly ι} (he : UniqueLine f p) (hp : p ≠ 0) (hf : f ≠ 0)
    (h : 0 < (pairing (pderiv a p) q).re) :
    0 < (pairing (pderiv a (f*p)) (f*q)).re := by
  obtain ⟨c,hc,hh⟩ := positive_scale he hp hf
  rw [adjoint,mul_assoc,← dual_apply,hh,smul_left,← adjoint,Complex.re_ofReal_mul]
  exact mul_pos hc h

include H in
theorem test (hi : 0 < i) (he : i ≤ N) (ha : pderiv a (φ i) = φ (i-1))
    (hz : ∀ j, 0 < j → j < i → pderiv a (φ j) = 0)
    {p : Poly ι} (hp : Flag φ n p) (hn : n ≤ N) :
    0 < (pairing (pderiv a (φ i * p)) (φ (i-1) * p)).re := by
  have h₀ (q : Poly ι) (hq : q ≠ 0) (hd : pderiv a q = 0) :
      0 < (pairing (pderiv a (φ i * q)) (φ (i-1) * q)).re := by
    rw [pderiv_mul,ha,hd,mul_zero,add_zero]
    exact positive (mul_ne_zero (H.ne _ (Nat.le_trans (Nat.sub_le _ _) he)) hq)
  induction hp with
  | unit => exact h₀ _ one_ne_zero pderiv_one
  | @mul j n p hj hjn hp ih =>
    have hjN := hjn.trans hn
    by_cases e : i ≤ j
    · rw [mul_left_comm (φ i),mul_left_comm (φ (i-1))]
      have hv := hp.insert hi e
      exact descend (H.lines j hj hjN _ hv)
        (hv.ne (fun k hk ↦ H.ne k (hk.trans hjN))) (H.ne j hjN) (ih hjN)
    have hq : Flag φ j (φ j * p) := .mul hj le_rfl hp
    exact h₀ _ (hq.ne (fun k hk ↦ H.ne k (hk.trans hjN)))
      (hq.partial_zero (fun k hk hkj ↦ hz k hk (lt_of_le_of_lt hkj (lt_of_not_ge e))))

end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral

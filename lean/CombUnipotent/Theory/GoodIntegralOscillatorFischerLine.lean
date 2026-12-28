import CombUnipotent.Theory.GoodIntegralOscillatorFischerMatrix

/-! # A highest line on a smaller compact group controls its Fischer norm -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer
variable {ι : Type} [Fintype ι]

/-- One-dimensional joint eigenspace on the rank of the multiplier.
The available fields include those using coordinates outside this rank. -/
def UniqueLine (f p : Poly ι) : Prop :=
  ∀ w : Poly ι, (∀ (A : ι → ι → ℂ) (a b : ℂ),
    field A p = a • p → field A f = b • f → field (opposite A) f = conj b • f →
    field A w = a • w) → ∃ c : ℂ, w = c • p

variable {f p : Poly ι}

theorem joint {A : ι → ι → ℂ} {a b : ℂ}
    (hp : field A p = a • p) (hf : field A f = b • f)
    (hb : field (opposite A) f = conj b • f) :
    field A (dual f (f*p)) = a • dual f (f*p) := by
  apply ext
  intro q
  rw [field_transpose,dual_apply,smul_left,dual_apply]
  have h := field_transpose A (f*p) (f*q)
  rw [field_product,field_product,hp,hf,hb,smul_mul_assoc,mul_smul_comm,smul_mul_assoc,
    add_left,add_right,smul_left,smul_left,smul_right,starRingEnd_self_apply] at h
  exact (add_left_cancel h).symm

theorem scale (h : UniqueLine f p) :
    ∃ c : ℂ, dual f (f*p) = c • p :=
  h _ fun _ _ _ hp hf hb ↦ joint hp hf hb

theorem positive_scale (h : UniqueLine f p) (hp : p ≠ 0) (hf : f ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ dual f (f*p) = (t:ℂ) • p := by
  obtain ⟨c,hc⟩ := scale h
  refine ⟨(pairing (f*p) (f*p)).re / (pairing p p).re,
    div_pos (positive (mul_ne_zero hf hp)) (positive hp),?_⟩
  have he := dual_apply f (f*p) p
  rw [hc,smul_left] at he
  rw [Complex.ofReal_div,real,real,← he,mul_div_cancel_right₀ _ (nonzero hp),hc]

end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral

import CombUnipotent.Theory.GoodIntegralOscillatorSkewRows

/-! # The eigenrelations inherited from opposite row fields -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Skew

variable {ι : Type} [Fintype ι]

def Joint (f p w : Poly ι) : Prop :=
  ∀ (A : ι → ι → ℂ) (a b : ℂ),
    field A p = a • p → field A f = b • f → field (opposite A) f = conj b • f →
    field A w = a • w

namespace Joint

theorem zero {f p w : Poly ι} (h : Joint f p w) {A : ι → ι → ℂ}
    (hp : field A p = 0) (hf : field A f = 0) (ht : field (opposite A) f = 0) :
    field A w = 0 := by
  simpa only [zero_smul] using
    h A 0 0 (by rw [hp,zero_smul]) (by rw [hf,zero_smul]) (by rw [ht,map_zero,zero_smul])

theorem unused {f p w : Poly ι} (h : Joint f p w) {u : ι}
    (hp : pderiv u p = 0) (hf : pderiv u f = 0) : pderiv u w = 0 := by
  have ht := h.zero (A := basic u u) (by rw [field_basic,hp,zero_mul])
    (by rw [field_basic,hf,zero_mul]) (by rw [opposite_basic,field_basic,hf,zero_mul])
  rw [field_basic] at ht
  exact (mul_eq_zero.mp ht).resolve_right (X_ne_zero u)

theorem alternating {f p w : Entries ι} (h : Joint f p w)
    (hp : Alternating p) (hf : Alternating f) : Alternating w := by
  intro i j
  have ht := h.zero (A := paired i j) (by rw [field_paired,hp i j,zero_mul])
    (by rw [field_paired,hf i j,zero_mul]) (paired_opposite hf _ _)
  rw [field_paired] at ht
  exact (mul_eq_zero.mp ht).resolve_right (X_ne_zero _)

end Joint
end Skew
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral

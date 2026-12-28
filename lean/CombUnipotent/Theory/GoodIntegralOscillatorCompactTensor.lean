import CombUnipotent.Theory.GoodIntegralOscillatorCompactDetection

/-! # The adjacent constituent in multiplication by a two-form entry -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Skew.Compact
open Pf

variable {n : ℕ} {x y : Fin n → ℤ} {p q : Poly (Slot (Fin n))}

open Proj

def entry (r t : Point (Fin n)) : Poly (Slot (Fin n)) :=
  X (r,t) - X (t,r)

theorem skew_coefficient (hq : Alternating q) (r t : Point (Fin n)) :
    pairing q (entry r t * p) = 2 * pairing (pderiv (r,t) q) p := by
  have ht : pderiv (t,r) q = -(pderiv (r,t) q) := eq_neg_of_add_eq_zero_right (hq r t)
  rw [entry,sub_mul,mul_comm (X _),mul_comm (X _)]
  have he (a b) : pairing q (a - b) = pairing q a - pairing q b := by
    rw [eq_sub_iff_add_eq,← add_right,sub_add_cancel]
  have hh (w) : pairing (-w) p = -pairing w p := by
    rw [← neg_one_smul ℂ w,smul_left,neg_one_mul]
  rw [he,← adjoint,← adjoint,ht,hh,sub_neg_eq_add,two_mul]

theorem Adjacent.tensor {i : Fin n} (h : Adjacent x y i) :
    ∃ a p q, Model p (liftWeight x a) ∧ Model q (liftWeight y a) ∧
      ∀ U : Submodule ℂ (Poly (Slot (Fin n))),
        Stable U → (∀ v ∈ U, Alternating v) →
        entry (i,false) (i,true) * p ∈ U → q ∈ U := by
  obtain ⟨a,p,q,hp,hq,hn⟩ := h.pair
  refine ⟨a,p,q,hp,hq,fun U hu hs he ↦ detect hu hs hq he ?_⟩
  rw [skew_coefficient hq.skew]
  refine mul_ne_zero two_ne_zero (fun h₀ ↦ ?_)
  change pairing (pderiv (diagonal i) q) p = 0 at h₀
  rw [h₀,Complex.zero_re] at hn
  exact lt_irrefl _ hn

end Skew.Compact
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral

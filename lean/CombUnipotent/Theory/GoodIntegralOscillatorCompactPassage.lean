import CombUnipotent.Theory.GoodIntegralOscillatorCompactJump
import CombUnipotent.Theory.GoodIntegralOscillatorCompactOpposite

/-! # Both polynomial Casimir passages at a regular edge -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Skew.Compact.Casimir
open Pf

variable {n : ℕ} {x y : Fin n → ℤ} {p q : Poly (Slot (Fin n))}

def Passage (x y : Fin n → ℤ) (i : Fin n) :=
  ∃ a p q, Model p (liftWeight x a) ∧ Model q (liftWeight y a) ∧
    ∀ U : Submodule ℂ (Poly (Slot (Fin n))), Proj.Stable U →
      jump a i p ∈ U → q ∈ U

variable {i : Fin n} (h : Adjacent x y i)
include h

theorem passage (he : x i - 2 * i.val ≠ 0) : Passage x y i := by
  obtain ⟨a,p,q,hp,hq,hn⟩ := h.pair
  refine ⟨a,p,q,hp,hq,fun U hu ht ↦ detect' hu hq ht (skew a i hp.skew) ?_⟩
  rw [coefficient h hp hq,edge,skew_coefficient hq.skew]
  have hc : (x i:ℂ) - 2 * i.val ≠ 0 := by exact_mod_cast he
  refine mul_ne_zero (mul_ne_zero (by norm_num) hc) (mul_ne_zero two_ne_zero ?_)
  intro h₀
  change pairing (pderiv (Skew.diagonal i) q) p = 0 at h₀
  rw [h₀,Complex.zero_re] at hn
  exact lt_irrefl _ hn

theorem passages (he : (x i - 2 * i.val - 1) * (x i - 2 * i.val) ≠ 0) :
    Passage x y i ∧ Passage (mirror y) (mirror x) i.rev := by
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp he
  exact ⟨passage h h₂,passage (reversed h) (by rw [wall h]; exact neg_ne_zero.mpr h₁)⟩

end Skew.Compact.Casimir
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral

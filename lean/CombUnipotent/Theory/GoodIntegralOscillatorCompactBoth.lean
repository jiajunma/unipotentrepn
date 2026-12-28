import CombUnipotent.Theory.GoodIntegralOscillatorCompactSkew

/-! # Adjacent highest vectors by skew multiplication and differentiation -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Skew.Compact
open Pf

variable {n : ℕ} {x y : Fin n → ℤ} {p q : Poly (Slot (Fin n))}

open Proj

theorem detect' {U : Submodule ℂ (Poly (Slot (Fin n)))} (hu : Stable U)
    (h : Model p x) (hq : q ∈ U) (hs : q ∈ skewSpace n) (hn : pairing p q ≠ 0) :
    p ∈ U := by
  have ht : Stable (U ⊓ skewSpace n) :=
    fun r t _ hw ↦ ⟨hu r t _ hw.1,stable n r t _ hw.2⟩
  exact (detect ht (fun _ hw ↦ hw.2) h ⟨hq,hs⟩ hn).1

theorem Adjacent.both {i : Fin n} (h : Adjacent x y i) :
    ∃ a p q, Model p (liftWeight x a) ∧ Model q (liftWeight y a) ∧
      ∀ U : Submodule ℂ (Poly (Slot (Fin n))), Stable U →
        (entry (i,false) (i,true) * p ∈ U → q ∈ U) ∧
        (pderiv (diagonal i) q ∈ U → p ∈ U) := by
  obtain ⟨a,p,q,hp,hq,hn⟩ := h.pair
  have he : pairing (pderiv (diagonal i) q) p ≠ 0 := by
    intro he
    rw [he,Complex.zero_re] at hn
    exact lt_irrefl _ hn
  refine ⟨a,p,q,hp,hq,fun U hu ↦ ⟨?_,?_⟩⟩
  · intro hm
    apply detect' hu hq hm (skew_mul (at_entry _ _) hp.skew)
    rw [skew_coefficient hq.skew]
    exact mul_ne_zero two_ne_zero he
  intro hm
  apply detect' hu hp hm (skew_partial hq.skew _)
  rw [← star]
  exact (map_ne_zero _).mpr he

end Skew.Compact
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral

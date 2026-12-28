import CombUnipotent.Theory.GoodIntegralOscillatorCompactEquivariance
import CombUnipotent.Theory.GoodIntegralOscillatorCompactRealization

/-! # Detection of a compact highest line by a nonzero Fischer coefficient -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Skew.Compact
open Pf

variable {n : ℕ} {x y : Fin n → ℤ} {p q : Poly (Slot (Fin n))}

open Proj

theorem detect {U : Submodule ℂ (Poly (Slot (Fin n)))} (hu : Stable U)
    (hs : ∀ v ∈ U, Alternating v) (h : Model p x) (hq : q ∈ U) (hn : pairing p q ≠ 0) :
    p ∈ U := by
  obtain ⟨T,ht,w,hw,hm,hq',hk⟩ := stable_match hu p q hq
  have he : Highest w (fun r ↦ (x r.1 : ℂ)) := by
    refine ⟨hs _ (ht hw),?_,?_⟩
    · intro r t hr
      have he := hm.eigen hw (hk r t _ hw) (by rw [opposite_row]; exact hk t r)
        (c := 0) (by rw [h.highest.raise _ _ hr,zero_smul])
      exact he.trans (zero_smul _ _)
    intro r
    exact hm.eigen hw (hk r r _ hw) (by rw [opposite_row]; exact hk r r) (h.degree r)
  obtain ⟨c,hc⟩ := unique h.highest he h.ne
  have hn' : c ≠ 0 := by
    intro hz
    have hv := hm _ hq'
    rw [hc,hz,zero_smul,zero_left] at hv
    exact hn hv.symm
  rw [hc] at hw
  simpa only [inv_smul_smul₀ hn'] using U.smul_mem c⁻¹ (ht hw)

end Skew.Compact
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral

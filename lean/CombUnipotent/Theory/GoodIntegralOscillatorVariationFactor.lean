import CombUnipotent.Theory.GoodIntegralOscillatorVariationChain
import CombUnipotent.Theory.SiegelGraphDensity

/-! # The determinant correction on a moving skew graph -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Variation

def factor (n : ℕ) (a : ℤ) (d : ℂ) :=
  ((‖d‖:ℂ)⁻¹ ^ n) * ((‖d‖:ℂ) / d) ^ (-a - (n:ℤ))

theorem unit (n : ℕ) (a : ℤ) : factor n a 1 = 1 := by simp [factor]

def drift (n : ℕ) (a : ℤ) (z : ℂ) := -(a:ℂ) * z + (a + 2*(n:ℂ)) * conj z

theorem jacobian (n : ℕ) (a : ℤ) {d : ℝ → ℂ} {z : ℂ} (h : d 0 = 1)
    (hd : HasDerivAt d (-2 * z) 0) :
    HasDerivAt (fun t ↦ factor n a (d t)) (drift n a z) 0 := by
  have hn := (SiegelGraph.real_norm hd h).ofReal_comp
  have hi := (hn.inv (by simp [h])).pow n
  have hq := hn.div hd (by simp [h])
  have hp := (hasDerivAt_zpow (-a - (n:ℤ)) _ (Or.inl
    (show ((fun t ↦ (‖d t‖:ℂ)) / d) 0 ≠ 0 by simp [h]))).comp 0 hq
  have hf := hi.fun_mul hp
  simp only [Function.comp_apply,Pi.div_apply,Pi.inv_apply,Pi.pow_apply,h,norm_one,
    Complex.ofReal_one,inv_one,one_pow,one_zpow,div_one,Complex.re_eq_add_conj,
    Int.cast_sub,Int.cast_neg,Int.cast_natCast,map_mul,map_neg,map_ofNat] at hf
  convert hf using 1 <;> try rfl
  unfold drift
  ring

end Variation
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral

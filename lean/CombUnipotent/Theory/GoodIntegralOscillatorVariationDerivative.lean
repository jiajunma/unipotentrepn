import CombUnipotent.Theory.GoodIntegralOscillatorVariationPair

/-! # Differentiating a section on graph coordinates -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Variation
open Skew Skew.Compact Skew.Compact.Casimir
open Complex (I)
variable {n : ℕ} {p : Poly (Slot (Fin n))} {Z : Slot (Fin n) → ℂ}
  (u v : Point (Fin n))

variable (a : ℤ) (i : Fin n) (p : Poly (Slot (Fin n)))
  {Y : Slot (Fin n) → ℂ} {c : ℂ} {d : ℝ → ℂ} {W : ℝ → Slot (Fin n) → ℂ}

theorem derivative (h : d 0 = 1)
    (hd : HasDerivAt d (-2 * (c * Z (Skew.diagonal i))) 0)
    (hw : W 0 = Z) (ht : ∀ j, HasDerivAt (fun t ↦ W t j)
      (c * cross (i,false) (i,true) Z j + conj c * Y j) 0) :
    HasDerivAt (fun t ↦ factor n a (d t) * eval (half (W t)) p)
      (velocity a i Z Y c p) 0 := by
  have hs : ∀ j, HasDerivAt (fun t ↦ half (W t) j) (variation i Z Y c j) 0 :=
    fun j ↦ (ht j).div_const _
  have hu := chain (Z := fun t ↦ half (W t)) (congrArg half hw) hs p
  have hv := (jacobian n a h hd).fun_mul hu
  rw [hw,h,unit,one_mul] at hv
  exact hv

end Variation
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral

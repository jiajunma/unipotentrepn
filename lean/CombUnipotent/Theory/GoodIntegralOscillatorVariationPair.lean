import CombUnipotent.Theory.GoodIntegralOscillatorVariationSkew

/-! # The two real graph derivatives isolate the noncompact complex direction -/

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

def variation (i : Fin n) (Z Y : Slot (Fin n) → ℂ) (c : ℂ) (j : Slot (Fin n)) :=
  (c * cross (i,false) (i,true) Z j + conj c * Y j) / 2

def velocity (a : ℤ) (i : Fin n) (Z Y : Slot (Fin n) → ℂ) (c : ℂ)
    (p : Poly (Slot (Fin n))) :=
  drift n a (c * Z (Skew.diagonal i)) * eval (half Z) p +
    rate (half Z) (variation i Z Y c) p

variable (Y : Slot (Fin n) → ℂ) (i : Fin n) (a : ℤ)

theorem together (j : Slot (Fin n)) :
    variation i Z Y 1 j + -I * variation i Z Y I j =
      cross (i,false) (i,true) Z j := by
  simp only [variation,map_one,Complex.conj_I]
  linear_combination (- (cross (i,false) (i,true) Z j - Y j) / 2) * Complex.I_sq

theorem change_factor (z : ℂ) :
    drift n a z + -I * drift n a (I*z) = -2 * (a:ℂ) * z := by
  simp only [drift,map_mul,Complex.conj_I]
  linear_combination ((a:ℂ) * z + (a + 2*(n:ℂ)) * conj z) * Complex.I_sq

theorem extract (hz : ∀ i j, Z (i,j) = -Z (j,i)) (hp : Alternating p) :
    velocity a i Z Y 1 p + -I * velocity a i Z Y I p =
      2 * eval (half Z) (direction a i p) := by
  simp only [velocity,one_mul,mul_add]
  rw [add_add_add_comm,rate_combine]
  simp only [together]
  rw [rate_skew _ _ hz hp,← mul_assoc (-I),← add_mul,change_factor,direction,
    map_sub,smul_eq_C_mul,map_mul,eval_C,map_mul,edge,at_entry _ _ hz,Skew.diagonal]
  ring

end Variation
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral

import CombUnipotent.Theory.GoodIntegralOscillatorCompactSymmetry

/-! # Testing a normalized Casimir commutator on neighbouring compact vectors -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Skew.Compact.Casimir
open Pf

variable {n : ℕ} {x y : Fin n → ℤ} {p q : Poly (Slot (Fin n))}

def edge (i : Fin n) := entry (i,false) (i,true)

def jump (a : ℤ) (i : Fin n) (p : Poly (Slot (Fin n))) :=
  operator n a (edge i * p) - edge i * operator n a p + (2:ℂ) • (edge i * p)

theorem skew (a : ℤ) (i : Fin n) (hp : Alternating p) : jump a i p ∈ skewSpace n := by
  have he := skew_mul (at_entry (i,false) (i,true)) hp
  exact (skewSpace n).add_mem ((skewSpace n).sub_mem (preserves (stable n) a he)
    (skew_mul (at_entry _ _) (preserves (stable n) a hp))) ((skewSpace n).smul_mem _ he)

variable {a : ℤ} {i : Fin n} (h : Adjacent x y i)
  (hp : Model p (liftWeight x a)) (hq : Model q (liftWeight y a))

include h hp hq

theorem coefficient :
    pairing q (jump a i p) = 4 * ((x i:ℂ) - 2 * i.val) * pairing q (edge i * p) := by
  have he (v w) : pairing q (v-w) = pairing q v - pairing q w := by
    rw [eq_sub_iff_add_eq,← add_right,sub_add_cancel]
  rw [jump,add_right,he,← self,eigen hp,eigen hq,mul_smul_comm,smul_left,smul_right,
    smul_right,map_intCast,map_ofNat]
  have hu : (value y:ℂ) - value x + 2 = 4 * ((x i:ℂ) - 2 * i.val) := by
    exact_mod_cast up h
  rw [← hu]
  ring

end Skew.Compact.Casimir
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral

import CombUnipotent.Theory.SiegelSymCasimirMirror

/-! # Casimir coefficients at all half-integral shifts -/

namespace BMSZ.Theory.SiegelSymCasimir
open BMSZ BMSZ.Theory BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis
open Fischer SiegelSymmetric SiegelCongruence SiegelSymCasimir
open Fischer.Skew.Compact (Adjacent liftWeight)
open scoped Classical ComplexConjugate

/-- Double the parameter before comparing with the zero-index jump. -/
theorem shift_jump (a r : ℤ) {n : ℕ} (i : Fin n) {p : Poly (Slot (Fin n))}
    (hp : Symmetric p) :
  jump 0 a i p + (2*(r:ℂ)) • (edge i * p) =
        (4:ℂ) • (2 * quadratic i p + ((r:ℂ)/2 - 2*a) • (edge i * p)) := by
  rw [formula _ _ _ hp]
  unfold direction
  module

/-- An adjacent highest pair measures the doubled coefficient. -/
theorem shift_pair {n : ℕ} {x y : Fin n → ℤ} {i : Fin n} (h : Adjacent x y i)
    {a : ℤ} {p q : Poly (Slot (Fin n))} (hp : Model p (liftWeight x a))
    (hq : Model q (liftWeight y a)) (r : ℤ) :
  pairing q (jump 0 a i p + (2*(r:ℂ)) • (edge i * p)) =
        2 * (4*(x i:ℂ) + r - 2*i.val) * pairing q (edge i * p) := by
  rw [Fischer.add_right, Fischer.smul_right, pair_jump h hp hq]
  simp only [map_mul, map_ofNat, map_intCast, Int.cast_zero]
  ring

/-- Reversal changes the sign of the coefficient, including its offset. -/
theorem shift_reverse {n : ℕ} {x y : Fin n → ℤ} {i : Fin n} (h : Adjacent x y i) (r : ℤ) :
  4 * mirror y i.rev + (2*((n:ℤ)+1)-r) - 2*i.rev.val =
        -(4*x i + r - 2*i.val) := by
  rw [mirror, Fin.rev_rev, h.move, Fin.val_rev]
  have hi := i.isLt
  omega

/-- An open wall for the floor of the shift is open for the exact shift. -/
theorem shift_open {n α : ℕ} {x : Fin n → ℤ} (i : Fin n)
    (h : 2*x i + (↑((n+1+α)/2 : ℕ) : ℤ) - i.val ≠ 0) :
  4*x i + ((n:ℤ)+1+α) - 2*i.val ≠ 0 := by
  omega

end BMSZ.Theory.SiegelSymCasimir

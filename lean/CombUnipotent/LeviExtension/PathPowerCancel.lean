import CombUnipotent.LeviExtension.ChartSeriesCharacter
import CombUnipotent.Orbit.Eigenflag.UniqueBranch

/-! # Membership in the ideal forces the character to vanish after power cancellation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {R B F J : Type} [CommRing R] [CommRing B] [Field F]
    (v : B →+* (J → R)) (g : R →+* B) (z : B) (I : Ideal B)
    (χ : B →+* F) (τ : R →+* F)

/-- Membership in the ideal forces the character to vanish after power cancellation -/
theorem path_power_cancel {n : ℕ} {y : B} (hI : I ≤ RingHom.ker χ) (hz : χ z ≠ 0) (hy : z ^ n * y ∈ I) : χ y = 0 := by
  have hzero : χ (z ^ n * y) = 0 := RingHom.mem_ker.mp (hI hy)
  rw [map_mul, map_pow] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero n hz)

end BMSZ.Theory.LeviExtension.Effective

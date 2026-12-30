import CombUnipotent.LeviExtension.PathPowerCancel
import CombUnipotent.LeviExtension.ChartSeriesCharacter
import CombUnipotent.Orbit.Eigenflag.UniqueBranch

/-! # Power exclusion gives the kernel inclusion -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {R B F J : Type} [CommRing R] [CommRing B] [Field F]
    (v : B →+* (J → R)) (g : R →+* B) (z : B) (I : Ideal B)
    (χ : B →+* F) (τ : R →+* F)

/-- Power exclusion gives the kernel inclusion. -/
theorem path_power_kernel (v : B →+* (J → R)) (z : B) (I : Ideal B) (χ : B →+* F) {m : ℕ} (hk : ∀ y : B, v y = 0 → z ^ (m + m) * y ∈ I) (hI : I ≤ RingHom.ker χ) (hz : χ z ≠ 0) : RingHom.ker v ≤ RingHom.ker χ := by
  intro y hy
  have hyv : v y = 0 := by
    simpa using hy
  have hχ : χ (z ^ (m + m) * y) = 0 := by
    simpa using hI (hk y hyv)
  rw [map_mul, map_pow] at hχ
  have hcy : χ y = 0 :=
    (mul_eq_zero.mp hχ).resolve_left (pow_ne_zero _ hz)
  simpa using hcy

end BMSZ.Theory.LeviExtension.Effective

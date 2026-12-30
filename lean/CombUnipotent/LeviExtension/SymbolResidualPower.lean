import CombUnipotent.LeviExtension.PairedSymbolPower
import CombUnipotent.LeviExtension.EffectiveFamily

/-! # The residual lift vanishes at exponent 2*n+1 -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S Ω X Y : Type} [CommRing S] [Algebra ℂ S] [Field Ω] [Algebra ℂ Ω]
    [Ring X] [Algebra ℂ X] [Ring Y] [Algebra ℂ Y] [FiniteDimensional ℂ Y]
    (j : X →ₗ[ℂ] Y) (a : Y) (e : G → Y ≃ₐ[ℂ] Y)
    {B : Subalgebra ℂ ((G → S) × Ω)}
    {c d : S} {c₀ d₀ : Ω} {u : S ⊗[ℂ] X} {x : Ω ⊗[ℂ] Y} {n : ℕ}

/-- The residual lift vanishes at exponent 2*n+1. -/
theorem symbol_residual_power (hj : ∀ x y, j (x*y) = j x * j y) (hu : u ^ n = 0) (g : G) :
    (act S (e g) (j.lTensor S u)) ^ (2*n+1) = 0 := by
  have hu' : u ^ (2 * n + 1) = 0 :=
    pow_eq_zero_of_le (by omega : n ≤ 2 * n + 1) hu
  have hinner : (j.lTensor S u) ^ (2 * n + 1) = 0 := by
    have hp := lift_power j hj u (show 0 < 2 * n + 1 by omega)
    first
    | rw [hp, hu', map_zero]
    | rw [← hp, hu', map_zero]
  rw [← map_pow, hinner, map_zero]

end BMSZ.Theory.LeviExtension.Effective

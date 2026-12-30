import CombUnipotent.LeviExtension.PairedSymbolPower
import CombUnipotent.LeviExtension.EffectiveFamily

/-! # The left residual term vanishes after applying the twisted algebra homomorphism -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S Ω X Y : Type} [CommRing S] [Algebra ℂ S] [Field Ω] [Algebra ℂ Ω]
    [Ring X] [Algebra ℂ X] [Ring Y] [Algebra ℂ Y] [FiniteDimensional ℂ Y]
    (j : X →ₗ[ℂ] Y) (a : Y) (e : G → Y ≃ₐ[ℂ] Y)
    {B : Subalgebra ℂ ((G → S) × Ω)}
    {c d : S} {c₀ d₀ : Ω} {u : S ⊗[ℂ] X} {x : Ω ⊗[ℂ] Y} {n : ℕ}

/-- The left residual term vanishes after applying the twisted algebra homomorphism. -/
theorem symbol_residual_left (hl : ∀ x, a * j x = 0) (g : G) : ((1 : S) ⊗ₜ[ℂ] e g a) * act S (e g) (j.lTensor S u) = 0 := by
  have h := congrArg (fun t => act S (e g) t) (lift_left j a hl u)
  rw [map_mul, map_zero, act_pure] at h
  exact h

end BMSZ.Theory.LeviExtension.Effective

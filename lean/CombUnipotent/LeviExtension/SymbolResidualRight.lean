import CombUnipotent.LeviExtension.PairedSymbolPower
import CombUnipotent.LeviExtension.EffectiveFamily

/-! # The right residual vanishes after acting -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S Ω X Y : Type} [CommRing S] [Algebra ℂ S] [Field Ω] [Algebra ℂ Ω]
    [Ring X] [Algebra ℂ X] [Ring Y] [Algebra ℂ Y] [FiniteDimensional ℂ Y]
    (j : X →ₗ[ℂ] Y) (a : Y) (e : G → Y ≃ₐ[ℂ] Y)
    {B : Subalgebra ℂ ((G → S) × Ω)}
    {c d : S} {c₀ d₀ : Ω} {u : S ⊗[ℂ] X} {x : Ω ⊗[ℂ] Y} {n : ℕ}

/-- The right residual vanishes after acting. -/
theorem symbol_residual_right (hr : ∀ x : X, j x * a = 0) (g : G) :
    act S (e g) (j.lTensor S u) * ((1 : S) ⊗ₜ[ℂ] e g a) = 0 := by
  have h := congrArg (fun t => act S (e g) t) (lift_right j a hr u)
  simpa only [map_mul, map_zero, act_pure] using h

end BMSZ.Theory.LeviExtension.Effective

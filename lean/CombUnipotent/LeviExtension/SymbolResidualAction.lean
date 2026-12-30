import CombUnipotent.LeviExtension.PairedSymbolPower
import CombUnipotent.LeviExtension.EffectiveFamily

/-! # The symbol minus its scalar summand equals the residual action -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S Ω X Y : Type} [CommRing S] [Algebra ℂ S] [Field Ω] [Algebra ℂ Ω]
    [Ring X] [Algebra ℂ X] [Ring Y] [Algebra ℂ Y] [FiniteDimensional ℂ Y]
    (j : X →ₗ[ℂ] Y) (a : Y) (e : G → Y ≃ₐ[ℂ] Y)
    {B : Subalgebra ℂ ((G → S) × Ω)}
    {c d : S} {c₀ d₀ : Ω} {u : S ⊗[ℂ] X} {x : Ω ⊗[ℂ] Y} {n : ℕ}

/-- The symbol minus its scalar summand equals the residual action. -/
theorem symbol_residual_action (g : G) :
    symbol j a e c u g - c • ((1 : S) ⊗ₜ[ℂ] e g a) =
      act S (e g) (j.lTensor S u) := by
  rw [symbol, map_add, act_smul, act_pure, add_sub_cancel_left]

end BMSZ.Theory.LeviExtension.Effective

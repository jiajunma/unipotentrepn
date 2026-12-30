import CombUnipotent.LeviExtension.SymbolResidualAction
import CombUnipotent.LeviExtension.PairedCoordinatesSub
import CombUnipotent.LeviExtension.PairedCoordinatesScalar
import CombUnipotent.LeviExtension.EffectiveFamily

/-! # Subtract the paired scalar multiple to isolate the residual action -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S Ω X Y : Type} [CommRing S] [Algebra ℂ S] [Field Ω] [Algebra ℂ Ω]
    [Ring X] [Algebra ℂ X] [Ring Y] [Algebra ℂ Y] [FiniteDimensional ℂ Y]
    (j : X →ₗ[ℂ] Y) (a : Y) (e : G → Y ≃ₐ[ℂ] Y)
    {B : Subalgebra ℂ ((G → S) × Ω)}
    {c d : S} {c₀ d₀ : Ω} {u : S ⊗[ℂ] X} {x : Ω ⊗[ℂ] Y} {n : ℕ}

/-- Subtract the paired scalar multiple to isolate the residual action. -/
theorem paired_residual_value {q₀ : Ω ⊗[ℂ] Y} (hp : ((fun _ : G ↦ c), c₀) ∈ B) (hX : pairedCoordinates B (symbol j a e c u) x) (hq : pairedCoordinates B (fun g : G ↦ (1 : S) ⊗ₜ[ℂ] e g a) q₀) : pairedCoordinates B (fun g : G ↦ act S (e g) (j.lTensor S u)) (x - c₀ • q₀) := by
  have hscaled := paired_coordinates_scalar hq hp
  have hsub :
      pairedCoordinates B
        (fun g : G ↦ symbol j a e c u g - c • ((1 : S) ⊗ₜ[ℂ] e g a))
        (x - c₀ • q₀) :=
    paired_coordinates_sub hX hscaled
  have hfun :
      (fun g : G ↦ symbol j a e c u g - c • ((1 : S) ⊗ₜ[ℂ] e g a)) =
        (fun g : G ↦ act S (e g) (j.lTensor S u)) := by
    funext g
    exact symbol_residual_action j a e g
  rw [hfun] at hsub
  exact hsub

end BMSZ.Theory.LeviExtension.Effective

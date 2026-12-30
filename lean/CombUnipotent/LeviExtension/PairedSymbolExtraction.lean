import CombUnipotent.LeviExtension.PairedSymbolPower
import CombUnipotent.LeviExtension.PairedSymbolGrading
import CombUnipotent.LeviExtension.EffectiveFamily

/-! # Paired symbol extraction follows by power grading and pointwise simplification -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S Ω X Y : Type} [CommRing S] [Algebra ℂ S] [Field Ω] [Algebra ℂ Ω]
    [Ring X] [Algebra ℂ X] [Ring Y] [Algebra ℂ Y] [FiniteDimensional ℂ Y]
    (j : X →ₗ[ℂ] Y) (a : Y) (e : G → Y ≃ₐ[ℂ] Y)
    {B : Subalgebra ℂ ((G → S) × Ω)}
    {c d : S} {c₀ d₀ : Ω} {u : S ⊗[ℂ] X} {x : Ω ⊗[ℂ] Y} {n : ℕ}

/-- Paired symbol extraction follows by power grading and pointwise simplification. -/
theorem paired_symbol_extraction
    (hj : ∀ x y, j (x * y) = j x * j y)
    (ha : a ^ 3 = a)
    (hl : ∀ x, a * j x = 0)
    (hr : ∀ x, j x * a = 0)
    (hc : d * c = 1)
    (hu : u ^ n = 0)
    (hd : ((fun _ : G ↦ d), d₀) ∈ B)
    (hX : pairedCoordinates B (symbol j a e c u) x) :
    pairedCoordinates B (fun g : G ↦ (1 : S) ⊗ₜ[ℂ] e g a)
      (d₀ ^ (2 * n + 1) • x ^ (2 * n + 1)) := by
  have h := paired_symbol_grading hX hd (2*n+1)
  simp_rw [symbol_power j a e hj ha hl hr hc hu] at h
  exact h

end BMSZ.Theory.LeviExtension.Effective

import CombUnipotent.LeviExtension.PairedProductZero
import CombUnipotent.LeviExtension.PairedPowerZero
import CombUnipotent.LeviExtension.PairedCoordinates

/-! # Transfer the ordered products and the power to the residual coordinates -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S Ω X : Type} [CommRing S] [Algebra ℂ S] [Field Ω] [Algebra ℂ Ω]
    [Ring X] [Algebra ℂ X] [FiniteDimensional ℂ X]
    {B : Subalgebra ℂ ((G → S) × Ω)}
    {u v : G → S ⊗[ℂ] X} {u₀ v₀ : Ω ⊗[ℂ] X}

/-- Transfer the ordered products and the power to the residual coordinates. -/
theorem paired_residual_equations
    (h0 : ∀ z : Ω, ((0 : G → S), z) ∈ B → z = 0)
    (hu : pairedCoordinates B u u₀)
    (hv : pairedCoordinates B v v₀)
    {n : ℕ}
    (hl : ∀ g : G, u g * v g = 0)
    (hr : ∀ g : G, v g * u g = 0)
    (hn : ∀ g : G, v g ^ n = 0) :
    u₀ * v₀ = 0 ∧ v₀ * u₀ = 0 ∧ IsNilpotent v₀ := by
  refine ⟨paired_product_zero h0 hu hv hl, paired_product_zero h0 hv hu hr, ?_⟩
  exact ⟨n, paired_power_zero h0 hv hn⟩

end BMSZ.Theory.LeviExtension.Effective

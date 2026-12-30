import CombUnipotent.LeviExtension.PairedCoordinatesPow
import CombUnipotent.LeviExtension.PairedCoordinatesScalar

/-! # Powers of a symbol can be scaled by powers of a compatible parameter -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S Ω X : Type} [CommRing S] [Algebra ℂ S] [Field Ω] [Algebra ℂ Ω]
    [Ring X] [Algebra ℂ X] [FiniteDimensional ℂ X]
    {B : Subalgebra ℂ ((G → S) × Ω)}
    {u v : G → S ⊗[ℂ] X} {u₀ v₀ : Ω ⊗[ℂ] X}

/-- Powers of a symbol can be scaled by powers of a compatible parameter. -/
theorem paired_symbol_grading (hu : pairedCoordinates B u u₀)
    {d : S} {d₀ : Ω} (hd : ((fun _ : G ↦ d), d₀) ∈ B) (n : ℕ) :
    pairedCoordinates B (fun g ↦ d ^ n • u g ^ n) (d₀ ^ n • u₀ ^ n) := by
  have eq : (fun _ : G ↦ d) ^ n = fun _ ↦ d ^ n := by
    funext g
    exact Pi.pow_apply _ _ _
  have hh : ((fun _ : G ↦ d ^ n), d₀ ^ n) ∈ B := by
    rw [← eq]
    exact B.pow_mem hd n
  exact paired_coordinates_scalar (paired_coordinates_pow hu n) hh

end BMSZ.Theory.LeviExtension.Effective

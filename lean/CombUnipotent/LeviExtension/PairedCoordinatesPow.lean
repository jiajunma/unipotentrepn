import CombUnipotent.LeviExtension.PairedCoordinatesPure
import CombUnipotent.LeviExtension.PairedCoordinatesMul

/-! # Every natural power preserves the coordinate comparison -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S Ω X : Type} [CommRing S] [Algebra ℂ S] [Field Ω] [Algebra ℂ Ω]
    [Ring X] [Algebra ℂ X] [FiniteDimensional ℂ X]
    {B : Subalgebra ℂ ((G → S) × Ω)}
    {u v : G → S ⊗[ℂ] X} {u₀ v₀ : Ω ⊗[ℂ] X}

/-- Every natural power preserves the coordinate comparison. -/
theorem paired_coordinates_pow (hu : pairedCoordinates B u u₀) (n : ℕ) :
    pairedCoordinates B (fun g ↦ u g ^ n) (u₀ ^ n) := by
  induction n with
  | zero =>
      simp only [pow_zero]
      exact paired_coordinates_pure B (1 : X)
  | succ n ih =>
      simp only [pow_succ]
      exact paired_coordinates_mul ih hu

end BMSZ.Theory.LeviExtension.Effective

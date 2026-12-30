import CombUnipotent.LeviExtension.PairedCoordinatesSub
import CombUnipotent.LeviExtension.PairedCoordinatesScalar

/-! # Removing the grading preserves the comparison for the residual matrix -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S Ω X Y : Type} [CommRing S] [Algebra ℂ S] [Field Ω] [Algebra ℂ Ω]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {B : Subalgebra ℂ ((G → S) × Ω)}
    {u v : G → S ⊗[ℂ] X} {u₀ v₀ : Ω ⊗[ℂ] X}

/-- Removing the grading preserves the comparison for the residual matrix. -/
theorem paired_symbol_residual {c : S} {c₀ : Ω}
    (hu : pairedCoordinates B (fun g ↦ c • u g + v g) (c₀ • u₀ + v₀))
    (hq : pairedCoordinates B u u₀) (hc : ((fun _ : G ↦ c), c₀) ∈ B) :
    pairedCoordinates B v v₀ := by
  have hscaled : pairedCoordinates B (fun g ↦ c • u g) (c₀ • u₀) :=
    paired_coordinates_scalar hq hc
  have hsub := paired_coordinates_sub hu hscaled
  simpa only [add_sub_cancel_left] using hsub

end BMSZ.Theory.LeviExtension.Effective

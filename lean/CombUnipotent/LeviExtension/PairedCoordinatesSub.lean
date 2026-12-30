import CombUnipotent.LeviExtension.PairedCoordinates

/-! # Paired coordinates are closed under differences -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S Ω X Y : Type} [CommRing S] [Algebra ℂ S] [Field Ω] [Algebra ℂ Ω]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {B : Subalgebra ℂ ((G → S) × Ω)}
    {u v : G → S ⊗[ℂ] X} {u₀ v₀ : Ω ⊗[ℂ] X}

/-- Paired coordinates are closed under differences. -/
theorem paired_coordinates_sub (hu : pairedCoordinates B u u₀)
    (hv : pairedCoordinates B v v₀) :
    pairedCoordinates B (fun g ↦ u g - v g) (u₀ - v₀) := by
  intro l
  simp only [map_sub]
  exact B.sub_mem (hu l) (hv l)

end BMSZ.Theory.LeviExtension.Effective

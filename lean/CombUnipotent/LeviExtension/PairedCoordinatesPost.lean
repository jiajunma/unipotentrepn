import CombUnipotent.LeviExtension.PairedCoordinates

/-! # A fixed complex linear map preserves paired coordinates -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S Ω X Y : Type} [CommRing S] [Algebra ℂ S] [Field Ω] [Algebra ℂ Ω]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {B : Subalgebra ℂ ((G → S) × Ω)}
    {u v : G → S ⊗[ℂ] X} {u₀ v₀ : Ω ⊗[ℂ] X}

/-- A fixed complex linear map preserves paired coordinates. -/
theorem paired_coordinates_post (hu : pairedCoordinates B u u₀) (f : X →ₗ[ℂ] Y) :
    pairedCoordinates B (fun g ↦ f.lTensor S (u g)) (f.lTensor Ω u₀) := by
  intro l
  simpa only [read_map] using hu (l.comp f)

end BMSZ.Theory.LeviExtension.Effective

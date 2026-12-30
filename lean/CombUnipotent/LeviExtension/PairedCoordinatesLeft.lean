import CombUnipotent.LeviExtension.PairedCoordinates

/-! # An injective linear embedding detects the paired coordinates of the middle matrix -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S Ω X Y : Type} [CommRing S] [Algebra ℂ S] [Field Ω] [Algebra ℂ Ω]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {B : Subalgebra ℂ ((G → S) × Ω)}
    {u v : G → S ⊗[ℂ] X} {u₀ v₀ : Ω ⊗[ℂ] X}

/-- An injective linear embedding detects the paired coordinates of the middle matrix. -/
theorem paired_coordinates_left (f : X →ₗ[ℂ] Y) (hf : Function.Injective f)
    (h : pairedCoordinates B (fun g ↦ f.lTensor S (u g)) (f.lTensor Ω u₀)) :
    pairedCoordinates B u u₀ := by
  intro l
  obtain ⟨p, hp⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  specialize h (l.comp p)
  simpa only [read_map, LinearMap.comp_assoc, hp, LinearMap.comp_id] using h

end BMSZ.Theory.LeviExtension.Effective

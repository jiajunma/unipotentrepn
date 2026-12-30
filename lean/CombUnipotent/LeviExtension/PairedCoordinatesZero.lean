import CombUnipotent.LeviExtension.PairedCoordinates

/-! # A zero first coordinate in the paired relation forces the second coordinate to vanish -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S Ω X : Type} [CommRing S] [Algebra ℂ S] [Field Ω] [Algebra ℂ Ω]
    [Ring X] [Algebra ℂ X] [FiniteDimensional ℂ X]
    {B : Subalgebra ℂ ((G → S) × Ω)}
    {u v : G → S ⊗[ℂ] X} {u₀ v₀ : Ω ⊗[ℂ] X}

/-- A zero first coordinate in the paired relation forces the second coordinate to vanish. -/
theorem paired_coordinates_zero (h0 : ∀ z : Ω, ((0 : G → S), z) ∈ B → z = 0) (hu : pairedCoordinates B u u₀) (hz : ∀ g : G, u g = 0) : u₀ = 0 := by
  apply read_ext
  intro l
  have hfun : (fun g ↦ read l (u g)) = (0 : G → S) := by
    funext g
    rw [hz g]
    simp
  have hmem : ((0 : G → S), read l u₀) ∈ B := by
    rw [← hfun]
    exact hu l
  have hzero : read l u₀ = 0 := h0 _ hmem
  rw [hzero]
  simp

end BMSZ.Theory.LeviExtension.Effective

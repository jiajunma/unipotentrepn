import CombUnipotent.LeviExtension.PairedCoordinatesZero
import CombUnipotent.LeviExtension.PairedCoordinatesMul
import CombUnipotent.LeviExtension.PairedCoordinates

/-! # A paired product with pointwise zero first coordinate has zero second coordinate -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S Ω X : Type} [CommRing S] [Algebra ℂ S] [Field Ω] [Algebra ℂ Ω]
    [Ring X] [Algebra ℂ X] [FiniteDimensional ℂ X]
    {B : Subalgebra ℂ ((G → S) × Ω)}
    {u v : G → S ⊗[ℂ] X} {u₀ v₀ : Ω ⊗[ℂ] X}

/-- A paired product with pointwise zero first coordinate has zero second coordinate. -/
theorem paired_product_zero
    (h0 : ∀ z : Ω, ((0 : G → S), z) ∈ B → z = 0)
    (hu : pairedCoordinates B u u₀)
    (hv : pairedCoordinates B v v₀)
    (hz : ∀ g : G, u g * v g = 0) :
    u₀ * v₀ = 0 := by
  have hmul : pairedCoordinates B (fun g => u g * v g) (u₀ * v₀) :=
    paired_coordinates_mul hu hv
  apply read_ext
  intro l
  have hmem := hmul l
  change ((fun g => read l (u g * v g)), read l (u₀ * v₀)) ∈ B at hmem
  have hfun : (fun g : G => read l (u g * v g)) = (0 : G → S) := by
    funext g
    rw [hz g]
    exact map_zero (read l)
  rw [hfun] at hmem
  have hlzero : read l (u₀ * v₀) = (0 : Ω) := h0 _ hmem
  rw [hlzero]
  simp

end BMSZ.Theory.LeviExtension.Effective

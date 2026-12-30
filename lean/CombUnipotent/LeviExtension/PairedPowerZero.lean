import CombUnipotent.LeviExtension.PairedCoordinatesZero
import CombUnipotent.LeviExtension.PairedCoordinatesPow
import CombUnipotent.LeviExtension.PairedCoordinates

/-! # A pointwise vanishing power forces its paired output power to vanish -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S Ω X : Type} [CommRing S] [Algebra ℂ S] [Field Ω] [Algebra ℂ Ω]
    [Ring X] [Algebra ℂ X] [FiniteDimensional ℂ X]
    {B : Subalgebra ℂ ((G → S) × Ω)}
    {u v : G → S ⊗[ℂ] X} {u₀ v₀ : Ω ⊗[ℂ] X}

/-- A pointwise vanishing power forces its paired output power to vanish. -/
theorem paired_power_zero (h0 : ∀ z : Ω, ((0 : G → S), z) ∈ B → z = 0)
    (hu : pairedCoordinates B u u₀) {n : ℕ} (hz : ∀ g : G, u g ^ n = 0) :
    u₀ ^ n = 0 := by
  apply read_ext
  intro l
  have hpow := paired_coordinates_pow hu n
  unfold pairedCoordinates at hpow
  have hp : (fun g ↦ read l (u g ^ n)) = (0 : G → S) := by
    funext g
    simp [hz g]
  have hmem : ((0 : G → S), read l (u₀ ^ n)) ∈ B := by
    simpa only [hp] using hpow l
  have hval := h0 (read l (u₀ ^ n)) hmem
  simpa using hval

end BMSZ.Theory.LeviExtension.Effective

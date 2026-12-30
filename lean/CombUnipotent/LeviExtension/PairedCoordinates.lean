import CombUnipotent.LeviExtension.EffectiveColumns

/-! # Comparing all entries of a family with a matrix over an extension -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S Ω X Y : Type} [CommRing S] [Algebra ℂ S] [Field Ω] [Algebra ℂ Ω]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {B : Subalgebra ℂ ((G → S) × Ω)}
    {u v : G → S ⊗[ℂ] X} {u₀ v₀ : Ω ⊗[ℂ] X}

/-- Each corresponding pair of linear coordinates belongs to the same
subalgebra. This keeps the geometric value and the effective coefficient
function together, even when the coefficient algebra has nilpotents. -/
def pairedCoordinates (B : Subalgebra ℂ ((G → S) × Ω)) (u : G → S ⊗[ℂ] X)
    (u₀ : Ω ⊗[ℂ] X) : Prop :=
  ∀ l : Dual ℂ X, ((fun g ↦ read l (u g)), read l u₀) ∈ B

end BMSZ.Theory.LeviExtension.Effective

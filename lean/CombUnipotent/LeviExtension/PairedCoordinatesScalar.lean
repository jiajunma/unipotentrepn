import CombUnipotent.LeviExtension.PairedCoordinates

/-! # A scalar pair in the comparison algebra acts on all paired coordinates -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S Ω X Y : Type} [CommRing S] [Algebra ℂ S] [Field Ω] [Algebra ℂ Ω]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {B : Subalgebra ℂ ((G → S) × Ω)}
    {u v : G → S ⊗[ℂ] X} {u₀ v₀ : Ω ⊗[ℂ] X}

/-- A scalar pair in the comparison algebra acts on all paired coordinates. -/
theorem paired_coordinates_scalar (hu : pairedCoordinates B u u₀)
    {c : G → S} {c₀ : Ω} (hc : (c, c₀) ∈ B) :
    pairedCoordinates B (fun g ↦ c g • u g) (c₀ • u₀) := by
  intro l
  simp only [read_smul]
  exact B.mul_mem hc (hu l)

end BMSZ.Theory.LeviExtension.Effective

import CombUnipotent.LeviExtension.PairedCoordinates

/-! # A common complex vector has paired coordinates -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S Ω X Y : Type} [CommRing S] [Algebra ℂ S] [Field Ω] [Algebra ℂ Ω]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {B : Subalgebra ℂ ((G → S) × Ω)}
    {u v : G → S ⊗[ℂ] X} {u₀ v₀ : Ω ⊗[ℂ] X}

/-- A common complex vector has paired coordinates. -/
theorem paired_coordinates_pure (B : Subalgebra ℂ ((G → S) × Ω)) (x : X) :
    pairedCoordinates B (fun _ ↦ (1 : S) ⊗ₜ[ℂ] x) ((1 : Ω) ⊗ₜ[ℂ] x) := by
  intro l
  simp only [read_pure, ← Algebra.algebraMap_eq_smul_one]
  exact B.algebraMap_mem (l x)

end BMSZ.Theory.LeviExtension.Effective

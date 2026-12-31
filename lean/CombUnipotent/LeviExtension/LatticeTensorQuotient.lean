import CombUnipotent.LeviExtension.CartanLayerLength

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct Pointwise
variable {A B M : Type} [CommRing A] [CommRing B] [AddCommGroup M]
    [Algebra A B] [Module A M]

/-- Annihilators grow in a quotient. -/
theorem lattice_tensor_quotient {U : Type} [AddCommGroup U] [Module B U] (P : Submodule B U) :
    Module.annihilator B U ≤ Module.annihilator B (U ⧸ P) := by
  intro a ha
  rw [Module.mem_annihilator] at ha ⊢
  intro x
  obtain ⟨u, rfl⟩ := P.mkQ_surjective x
  rw [← map_smul, ha u, map_zero]

end BMSZ.Theory.LeviExtension.Effective

import CombUnipotent.LeviExtension.CartanLayerLength

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct Pointwise
variable {A B M : Type} [CommRing A] [CommRing B] [AddCommGroup M]
    [Algebra A B] [Module A M]

/-- The time parameter kills its special fibre. -/
theorem lattice_tensor_parameter {U : Type} [AddCommGroup U] [Module B U] (z : B) :
    z ∈ Module.annihilator B (U ⧸ (z • (⊤ : Submodule B U))) := by
  rw [Module.mem_annihilator]
  intro x
  obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ x
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨u, Submodule.mem_top, rfl⟩

end BMSZ.Theory.LeviExtension.Effective

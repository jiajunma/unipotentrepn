import CombUnipotent.LeviExtension.EntryTensorKill
import CombUnipotent.LeviExtension.EntryTensorRelations
import CombUnipotent.LeviExtension.ActionExtensionApply

/-! # The relation span lies in the kernel -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable (Ω B M : Type) [Field Ω] [Algebra ℂ Ω] [CommRing B] [Algebra ℂ B]
    [Algebra B Ω] [IsScalarTower ℂ B Ω]
    [AddCommGroup M] [Module ℂ M] [Module B M] [IsScalarTower ℂ B M]
    {ι : Type}

/-- The relation span lies in the kernel. -/
theorem entry_tensor_relations_map (b : ι → B) (f : (Ω ⊗[ℂ] M) →ₗ[Ω] (Ω ⊗[B] M)) (hf : ∀ (z : Ω) (m : M), f (z ⊗ₜ[ℂ] m) = z ⊗ₜ[B] m) : entryTensorRelations Ω B M b ≤ LinearMap.ker f := by
  rw [entryTensorRelations]
  apply Submodule.span_le.2
  rintro x ⟨v, rfl⟩
  change f (actionExtension Ω B M (b v.1) v.2 -
    algebraMap B Ω (b v.1) • v.2) = 0
  rw [map_sub, map_smul, entry_tensor_kill Ω B M f hf]
  exact sub_self _

end BMSZ.Theory.LeviExtension.Effective

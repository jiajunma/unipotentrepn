import CombUnipotent.LeviExtension.EntryTensorBalanced
import CombUnipotent.LeviExtension.ActionExtensionApply
import CombUnipotent.LeviExtension.EntryTensorRelations

/-! # The unit class satisfies the scalar relation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable (Ω B M : Type) [Field Ω] [Algebra ℂ Ω] [CommRing B] [Algebra ℂ B]
    [Algebra B Ω] [IsScalarTower ℂ B Ω]
    [AddCommGroup M] [Module ℂ M] [Module B M] [IsScalarTower ℂ B M]
    {ι : Type}

/-- The unit class satisfies the scalar relation. -/
theorem entry_tensor_unit_class (b : ι → B)
    (hb : Algebra.adjoin ℂ (Set.range b) = ⊤) (r : B) (m : M) :
    (entryTensorRelations Ω B M b).mkQ ((1 : Ω) ⊗ₜ[ℂ] (r • m)) =
      algebraMap B Ω r •
        (entryTensorRelations Ω B M b).mkQ ((1 : Ω) ⊗ₜ[ℂ] m) := by
  have h := entry_tensor_balanced Ω B M b hb r ((1 : Ω) ⊗ₜ[ℂ] m)
  rw [action_extension_apply Ω B M r (1 : Ω) m] at h
  have hq :
      (entryTensorRelations Ω B M b).mkQ
        ((1 : Ω) ⊗ₜ[ℂ] (r • m) -
          algebraMap B Ω r • ((1 : Ω) ⊗ₜ[ℂ] m)) = 0 := by
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact h
  rw [map_sub, map_smul] at hq
  exact sub_eq_zero.mp hq

end BMSZ.Theory.LeviExtension.Effective

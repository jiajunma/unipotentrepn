import CombUnipotent.LeviExtension.EntryTensorUnitClass
import CombUnipotent.LeviExtension.EntryTensorRelations
import CombUnipotent.LeviExtension.ActionExtensionApply

/-! # Construct the Ω-linear map and verify it on pure tensors -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable (Ω B M : Type) [Field Ω] [Algebra ℂ Ω] [CommRing B] [Algebra ℂ B]
    [Algebra B Ω] [IsScalarTower ℂ B Ω]
    [AddCommGroup M] [Module ℂ M] [Module B M] [IsScalarTower ℂ B M]
    {ι : Type}

/-- Construct the Ω-linear map and verify it on pure tensors. -/
theorem entry_tensor_reverse (b : ι → B)
    (hb : Algebra.adjoin ℂ (Set.range b) = ⊤) :
    ∃ g : (Ω ⊗[B] M) →ₗ[Ω]
        ((Ω ⊗[ℂ] M) ⧸ entryTensorRelations Ω B M b),
      ∀ (z : Ω) (m : M),
        g (z ⊗ₜ[B] m) =
          (entryTensorRelations Ω B M b).mkQ (z ⊗ₜ[ℂ] m) := by
  have aux : ∀ (Y : Type) [AddCommGroup Y] [Module Ω Y]
      (q : (Ω ⊗[ℂ] M) →ₗ[Ω] Y),
      (∀ (r : B) (m : M),
        q ((1 : Ω) ⊗ₜ[ℂ] (r • m)) =
          algebraMap B Ω r • q ((1 : Ω) ⊗ₜ[ℂ] m)) →
      ∃ g : (Ω ⊗[B] M) →ₗ[Ω] Y, ∀ (z : Ω) (m : M),
        g (z ⊗ₜ[B] m) = q (z ⊗ₜ[ℂ] m) := by
    intro Y _ _ q hq
    letI : Module B Y := Module.compHom Y (algebraMap B Ω)
    letI : IsScalarTower B Ω Y := IsScalarTower.of_compHom B Ω Y
    let f : M →ₗ[B] Y :=
      { toFun := fun m => q ((1 : Ω) ⊗ₜ[ℂ] m)
        map_add' := by
          intro m n
          rw [TensorProduct.tmul_add, map_add]
        map_smul' := by
          intro r m
          change
            q ((1 : Ω) ⊗ₜ[ℂ] (r • m)) =
              algebraMap B Ω r • q ((1 : Ω) ⊗ₜ[ℂ] m)
          exact hq r m }
    refine ⟨LinearMap.liftBaseChange Ω f, ?_⟩
    intro z m
    rw [LinearMap.liftBaseChange_tmul]
    change
      z • q ((1 : Ω) ⊗ₜ[ℂ] m) = q (z ⊗ₜ[ℂ] m)
    have h : z • ((1 : Ω) ⊗ₜ[ℂ] m) = z ⊗ₜ[ℂ] m := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [← h, map_smul]
  exact aux _ ((entryTensorRelations Ω B M b).mkQ)
    (fun r m => entry_tensor_unit_class Ω B M b hb r m)

end BMSZ.Theory.LeviExtension.Effective

import CombUnipotent.LeviExtension.EntryTensorForward
import CombUnipotent.LeviExtension.EntryTensorRelationsMap
import CombUnipotent.LeviExtension.EntryTensorRelations
import CombUnipotent.LeviExtension.ActionExtensionApply

/-! # Descend the canonical Ω-linear map from E to Z along q -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable (Ω B M : Type) [Field Ω] [Algebra ℂ Ω] [CommRing B] [Algebra ℂ B]
    [Algebra B Ω] [IsScalarTower ℂ B Ω]
    [AddCommGroup M] [Module ℂ M] [Module B M] [IsScalarTower ℂ B M]
    {ι : Type}

/-- Descend the canonical Ω-linear map from E to Z along q. -/
theorem entry_tensor_quotient (b : ι → B) :
    let E := Ω ⊗[ℂ] M
    let Z := Ω ⊗[B] M
    let P := entryTensorRelations Ω B M b
    let W := E ⧸ P
    let q := P.mkQ
    ∃ f : W →ₗ[Ω] Z, ∀ (z : Ω) (m : M), f (q (z ⊗ₜ[ℂ] m)) = z ⊗ₜ[B] m := by
  dsimp only
  obtain ⟨g, hg⟩ := entry_tensor_forward Ω B M
  have hP : entryTensorRelations Ω B M b ≤ LinearMap.ker g :=
    entry_tensor_relations_map Ω B M b g hg
  refine ⟨Submodule.liftQ _ g hP, ?_⟩
  intro z m
  change g (z ⊗ₜ[ℂ] m) = z ⊗ₜ[B] m
  exact hg z m

end BMSZ.Theory.LeviExtension.Effective

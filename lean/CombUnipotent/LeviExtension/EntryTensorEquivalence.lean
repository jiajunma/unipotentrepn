import CombUnipotent.LeviExtension.EntryTensorQuotient
import CombUnipotent.LeviExtension.EntryTensorReverse
import CombUnipotent.LeviExtension.EntryTensorLeftInverse
import CombUnipotent.LeviExtension.EntryTensorRightInverse
import CombUnipotent.LeviExtension.EntryTensorRelations
import CombUnipotent.LeviExtension.ActionExtensionApply

/-! # The quotient and target tensor products are canonically Ω-linearly equivalent -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable (Ω B M : Type) [Field Ω] [Algebra ℂ Ω] [CommRing B] [Algebra ℂ B]
    [Algebra B Ω] [IsScalarTower ℂ B Ω]
    [AddCommGroup M] [Module ℂ M] [Module B M] [IsScalarTower ℂ B M]
    {ι : Type}

/-- The quotient and target tensor products are canonically Ω-linearly equivalent. -/
theorem entry_tensor_equivalence (b : ι → B)
    (hb : Algebra.adjoin ℂ (Set.range b) = ⊤) :
    ∃ e : ((Ω ⊗[ℂ] M) ⧸
        (Submodule.span Ω (Set.range fun v : ι × (Ω ⊗[ℂ] M) ↦
          actionExtension Ω B M (b v.1) v.2 -
            algebraMap B Ω (b v.1) • v.2))) ≃ₗ[Ω] (Ω ⊗[B] M),
      ∀ (z : Ω) (m : M),
        e ((Submodule.span Ω (Set.range fun v : ι × (Ω ⊗[ℂ] M) ↦
          actionExtension Ω B M (b v.1) v.2 -
            algebraMap B Ω (b v.1) • v.2)).mkQ (z ⊗ₜ[ℂ] m)) =
          z ⊗ₜ[B] m := by
  obtain ⟨f, hf⟩ := entry_tensor_quotient Ω B M b
  obtain ⟨g, hg⟩ := entry_tensor_reverse Ω B M b hb
  refine ⟨
    { toLinearMap := f
      invFun := g
      left_inv := entry_tensor_left_inverse Ω B M b f g hf hg
      right_inv := entry_tensor_right_inverse Ω B M b f g hf hg }, ?_⟩
  intro z m
  exact hf z m

end BMSZ.Theory.LeviExtension.Effective

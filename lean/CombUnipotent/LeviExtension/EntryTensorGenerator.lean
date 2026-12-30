import CombUnipotent.LeviExtension.ActionExtension
import CombUnipotent.LeviExtension.EntryTensorRelations
import CombUnipotent.LeviExtension.ActionExtensionApply

/-! # Each displayed relation is a spanning generator -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable (Ω B M : Type) [Field Ω] [Algebra ℂ Ω] [CommRing B] [Algebra ℂ B]
    [Algebra B Ω] [IsScalarTower ℂ B Ω]
    [AddCommGroup M] [Module ℂ M] [Module B M] [IsScalarTower ℂ B M]
    {ι : Type}

/-- Each displayed relation is a spanning generator. -/
theorem entry_tensor_generator (b : ι → B) (i : ι) (w : Ω ⊗[ℂ] M) :
    actionExtension Ω B M (b i) w - algebraMap B Ω (b i) • w ∈
      entryTensorRelations Ω B M b := by
  exact Submodule.subset_span ⟨(i, w), rfl⟩

end BMSZ.Theory.LeviExtension.Effective

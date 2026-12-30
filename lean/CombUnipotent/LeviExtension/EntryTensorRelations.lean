import CombUnipotent.LeviExtension.ActionExtensionApply

/-! # Evaluation relations on a scalar extension -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable (Ω B M : Type) [Field Ω] [Algebra ℂ Ω] [CommRing B] [Algebra ℂ B]
    [Algebra B Ω] [IsScalarTower ℂ B Ω]
    [AddCommGroup M] [Module ℂ M] [Module B M] [IsScalarTower ℂ B M]
    {ι : Type}

/-- The span of the differences for a specified family of coefficients.
The algebra structure on the field gives the values of the coefficients. -/
def entryTensorRelations (b : ι → B) : Submodule Ω (Ω ⊗[ℂ] M) :=
  Submodule.span Ω (Set.range fun v : ι × (Ω ⊗[ℂ] M) ↦
    actionExtension Ω B M (b v.1) v.2 - algebraMap B Ω (b v.1) • v.2)

end BMSZ.Theory.LeviExtension.Effective

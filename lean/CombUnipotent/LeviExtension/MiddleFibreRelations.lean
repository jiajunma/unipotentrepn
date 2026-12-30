import CombUnipotent.LeviExtension.MiddleEntryValue

/-! # The middle fibre relations over the geometric field -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open Analysis.SectionTen.Moment

variable {W Ω : Type} [AddCommGroup W] [Module ℂ W]
    [Field Ω] [Algebra ℂ Ω] (N : Type) [AddCommGroup N] [Module ℂ N]
    [Module (Poly W) N] [IsScalarTower ℂ (Poly W) N]

/-- The middle fibre relations over the geometric field. -/
def middleFibreRelations (y₀ : Ω ⊗[ℂ] End ℂ W) : Submodule Ω (Ω ⊗[ℂ] N) :=
  Submodule.span Ω (Set.range fun v : Coordinate W × (Ω ⊗[ℂ] N) ↦
    middleEntryValue N y₀ v.1 v.2)

end BMSZ.Theory.LeviExtension.Effective

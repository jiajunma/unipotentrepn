import CombUnipotent.LeviExtension.RelationPredicate

/-! # The subspace imposed by a family of entry values -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {R Ω M : Type} [CommRing R] [Algebra ℂ R] [Field Ω] [Algebra ℂ Ω]
    [AddCommGroup M] [Module Ω M]

/-- The span over the value field of all differences of coefficient
and scalar actions, indexed by entries and vectors. -/
def pointRelations (M : Type) [AddCommGroup M] [Module Ω M]
    {B : Subalgebra ℂ R} [Module B M] {I : Type} (b : I → B) (z : I → Ω) :
    Submodule Ω M :=
  Submodule.span Ω (Set.range fun v : I × M ↦ b v.1 • v.2 - z v.1 • v.2)

end BMSZ.Theory.LeviExtension.Effective

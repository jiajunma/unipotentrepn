import CombUnipotent.LeviExtension.EffectiveEntry

/-! # Comparing a coefficient operator with a prescribed scalar -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {R Ω M : Type} [CommRing R] [Algebra ℂ R] [Field Ω] [Algebra ℂ Ω]
    [AddCommGroup M] [Module Ω M]

/-- The difference of these actions takes every vector into the relation
subspace. No stability under the entire coefficient algebra is required. -/
def relationPredicate (B : Subalgebra ℂ R) [Module B M] (P : Submodule Ω M)
    (x : R × Ω) : Prop :=
  ∃ b : B, b.val = x.1 ∧ ∀ m : M, b • m - x.2 • m ∈ P

end BMSZ.Theory.LeviExtension.Effective

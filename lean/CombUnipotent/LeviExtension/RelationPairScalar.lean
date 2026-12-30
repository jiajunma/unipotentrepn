import CombUnipotent.LeviExtension.RelationPredicate

/-! # All complex constants satisfy the relation on coefficients and values -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {R Ω M : Type} [CommRing R] [Algebra ℂ R] [Field Ω] [Algebra ℂ Ω]
    [AddCommGroup M] [Module Ω M]
    {B : Subalgebra ℂ R} [Module B M] {P : Submodule Ω M}

/-- All complex constants satisfy the relation on coefficients and values. -/
theorem relation_pair_scalar [Module ℂ M] [IsScalarTower ℂ Ω M] [IsScalarTower ℂ B M]
    (P : Submodule Ω M) (a : ℂ) :
    relationPredicate B P (algebraMap ℂ (R × Ω) a) := by
  refine ⟨algebraMap ℂ B a, rfl, ?_⟩
  intro m
  change (algebraMap ℂ B a) • m - (algebraMap ℂ Ω a) • m ∈ P
  simp only [IsScalarTower.algebraMap_smul, sub_self]
  exact P.zero_mem

end BMSZ.Theory.LeviExtension.Effective

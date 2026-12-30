import CombUnipotent.LeviExtension.RelationPredicate

/-! # For a specified coefficient, compatibility means its difference from the scalar has image in the relation subspace -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {R Ω M : Type} [CommRing R] [Algebra ℂ R] [Field Ω] [Algebra ℂ Ω]
    [AddCommGroup M] [Module Ω M]
    {B : Subalgebra ℂ R} [Module B M] {P : Submodule Ω M}

/-- For a specified coefficient, compatibility means its difference from the scalar has image in the relation subspace. -/
theorem relation_pair_value (b : B) (z : Ω) :
    relationPredicate B P (b.val, z) ↔ ∀ m : M, b • m - z • m ∈ P := by
  constructor
  · rintro ⟨b', hb', h⟩
    have hbb : b' = b := Subtype.ext hb'
    subst b'
    exact h
  · intro h
    exact ⟨b, rfl, h⟩

end BMSZ.Theory.LeviExtension.Effective

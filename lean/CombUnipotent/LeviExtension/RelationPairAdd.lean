import CombUnipotent.LeviExtension.RelationPredicate

/-! # Compatible pairs of coefficients and values are closed under addition -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {R Ω M : Type} [CommRing R] [Algebra ℂ R] [Field Ω] [Algebra ℂ Ω]
    [AddCommGroup M] [Module Ω M]
    {B : Subalgebra ℂ R} [Module B M] {P : Submodule Ω M}

/-- Compatible pairs of coefficients and values are closed under addition. -/
theorem relation_pair_add {x y : R × Ω}
    (hx : relationPredicate B P x) (hy : relationPredicate B P y) :
    relationPredicate B P (x + y) := by
  obtain ⟨b, he, hb⟩ := hx
  obtain ⟨b', he', hb'⟩ := hy
  refine ⟨b + b', ?_, ?_⟩
  · change b.val + b'.val = x.1 + y.1
    rw [he, he']
  · intro m
    have heq : (b + b') • m - (x.2 + y.2) • m =
        (b • m - x.2 • m) + (b' • m - y.2 • m) := by
      simp only [add_smul]
      abel
    change (b + b') • m - (x.2 + y.2) • m ∈ P
    rw [heq]
    exact P.add_mem (hb m) (hb' m)

end BMSZ.Theory.LeviExtension.Effective

import CombUnipotent.LeviExtension.RelationPredicate

/-! # Compatible pairs of coefficients and values are closed under multiplication -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {R Ω M : Type} [CommRing R] [Algebra ℂ R] [Field Ω] [Algebra ℂ Ω]
    [AddCommGroup M] [Module Ω M]
    {B : Subalgebra ℂ R} [Module B M] {P : Submodule Ω M}

/-- Compatible pairs of coefficients and values are closed under multiplication. -/
theorem relation_pair_mul {x y : R × Ω}
    (hx : relationPredicate B P x) (hy : relationPredicate B P y) :
    relationPredicate B P (x * y) := by
  obtain ⟨b, hbval, hb⟩ := hx
  obtain ⟨b', hbval', hb'⟩ := hy
  refine ⟨b * b', ?_, ?_⟩
  · change b.val * b'.val = x.1 * y.1
    rw [hbval, hbval']
  · intro m
    change (b * b') • m - (x.2 * y.2) • m ∈ P
    have heq :
        (b * b') • m - (x.2 * y.2) • m =
          (b • (b' • m) - x.2 • (b' • m)) +
            x.2 • (b' • m - y.2 • m) := by
      simp only [mul_smul, smul_sub]
      abel
    rw [heq]
    exact P.add_mem (hb (b' • m)) (P.smul_mem x.2 (hb' m))

end BMSZ.Theory.LeviExtension.Effective

import CombUnipotent.LeviExtension.RelationPairValue

/-! # An invertible parameter imposes the inverse relation on the same subspace -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {R Ω M : Type} [CommRing R] [Algebra ℂ R] [Field Ω] [Algebra ℂ Ω]
    [AddCommGroup M] [Module Ω M]
    {B : Subalgebra ℂ R} [Module B M] {P : Submodule Ω M}

/-- An invertible parameter imposes the inverse relation on the same subspace. -/
theorem relation_pair_inverse {b d : B} {z w : Ω}
    (hb : relationPredicate B P (b.val, z)) (hd : b * d = 1) (hw : w * z = 1) :
    relationPredicate B P (d.val, w) := by
  apply (relation_pair_value d w).mpr
  intro m
  have hb' := (relation_pair_value b z).mp hb (d • m)
  simp only [← mul_smul, hd, one_smul] at hb'
  have h := P.smul_mem w hb'
  simp only [smul_sub, ← mul_smul, hw, one_smul] at h
  simpa only [neg_sub] using P.neg_mem h

end BMSZ.Theory.LeviExtension.Effective

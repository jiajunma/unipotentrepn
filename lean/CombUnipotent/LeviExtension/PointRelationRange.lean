import CombUnipotent.LeviExtension.RelationPairValue
import CombUnipotent.LeviExtension.PointRelations

/-! # Containment of the relation span is equivalent to compatibility of all the prescribed pairs -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {R Ω M : Type} [CommRing R] [Algebra ℂ R] [Field Ω] [Algebra ℂ Ω]
    [AddCommGroup M] [Module Ω M]
    {B : Subalgebra ℂ R} [Module B M] {P : Submodule Ω M}

/-- Containment of the relation span is equivalent to compatibility of all the prescribed pairs. -/
theorem point_relation_range {I : Type} (b : I → B) (z : I → Ω) :
    pointRelations M b z ≤ P ↔ ∀ i, relationPredicate B P ((b i).val, z i) := by
  constructor
  · intro h
    unfold pointRelations at h
    intro i
    apply (relation_pair_value (b i) (z i)).mpr
    intro m
    apply h
    exact Submodule.subset_span ⟨(i, m), rfl⟩
  · intro h
    unfold pointRelations
    apply Submodule.span_le.mpr
    rintro x ⟨⟨i, m⟩, rfl⟩
    exact (relation_pair_value (b i) (z i)).mp (h i) m

end BMSZ.Theory.LeviExtension.Effective

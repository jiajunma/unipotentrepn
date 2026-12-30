import CombUnipotent.LeviExtension.RelationPairAdd
import CombUnipotent.LeviExtension.RelationPairMul
import CombUnipotent.LeviExtension.RelationPairScalar

/-! # A comparison algebra defined directly on the module -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {R Ω M : Type} [CommRing R] [Algebra ℂ R] [Field Ω] [Algebra ℂ Ω]
    [AddCommGroup M] [Module Ω M]

/-- A pair belongs to this algebra exactly when the two actions agree
modulo the given subspace on every vector. -/
def relationPairRing (B : Subalgebra ℂ R) [Module B M] [Module ℂ M]
    [IsScalarTower ℂ Ω M] [IsScalarTower ℂ B M] (P : Submodule Ω M) :
    Subalgebra ℂ (R × Ω) where
  carrier := {x | relationPredicate B P x}
  add_mem' := fun hx hy ↦ relation_pair_add hx hy
  mul_mem' := fun hx hy ↦ relation_pair_mul hx hy
  algebraMap_mem' a := relation_pair_scalar P a

end BMSZ.Theory.LeviExtension.Effective

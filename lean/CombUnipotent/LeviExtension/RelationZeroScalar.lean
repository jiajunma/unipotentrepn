import CombUnipotent.LeviExtension.RelationPairValue
import CombUnipotent.LeviExtension.RelationPairRing

/-! # A zero first coordinate forces the second coordinate to vanish -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {R Ω M : Type} [CommRing R] [Algebra ℂ R] [Field Ω] [Algebra ℂ Ω]
    [AddCommGroup M] [Module Ω M] (B : Subalgebra ℂ R) [Module B M] [Module ℂ M]
    [IsScalarTower ℂ Ω M] [IsScalarTower ℂ B M] (P : Submodule Ω M)

/-- A zero first coordinate forces the second coordinate to vanish. -/
theorem relation_zero_scalar (hP : P ≠ ⊤) (z : Ω) (hz : ((0 : R), z) ∈ relationPairRing B P) : z = 0 := by
  change relationPredicate B P ((0 : R), z) at hz
  have hmem : ∀ m : M, (0 : B) • m - z • m ∈ P := by
    apply (relation_pair_value (B := B) (P := P) (0 : B) z).mp
    simpa using hz
  have hneg : ∀ m : M, -(z • m) ∈ P := by
    intro m
    simpa only [zero_smul, zero_sub] using hmem m
  have hpos : ∀ m : M, z • m ∈ P := by
    intro m
    simpa using P.neg_mem (hneg m)
  by_contra hz0
  apply hP
  refine le_antisymm le_top ?_
  intro m _
  have hm := P.smul_mem z⁻¹ (hpos m)
  rw [← mul_smul, inv_mul_cancel₀ hz0, one_smul] at hm
  exact hm

end BMSZ.Theory.LeviExtension.Effective

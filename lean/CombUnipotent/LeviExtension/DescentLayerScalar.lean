import Mathlib.RingTheory.QuotSMulTop
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.TensorProduct.Tower
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.AffineLayerBasis

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment BMSZ.Orbit.Eigenflag Module
open scoped TensorProduct Pointwise

variable {A R B M N : Type} [CommRing A] [CommRing R] [CommRing B]
    [Algebra A R] [Algebra R B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- A linear equivalence over a surjective base is linear over the quotient. -/
theorem descent_scalar [Module R M] [IsScalarTower A R M] [Module R N] [IsScalarTower A R N] (hs : Function.Surjective (algebraMap A R)) (e : M ≃ₗ[A] N) : Nonempty (M ≃ₗ[R] N) := by
  refine ⟨{ e.toEquiv with
    map_add' := fun x y => e.map_add x y
    map_smul' := fun r x => ?_ }⟩
  obtain ⟨a, rfl⟩ := hs r
  change e (algebraMap A R a • x) = algebraMap A R a • e x
  rw [IsScalarTower.algebraMap_smul R a x, IsScalarTower.algebraMap_smul R a (e x)]
  exact e.map_smul a x

end BMSZ.Theory.LeviExtension.Effective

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

/-- The kernel of scalars kills any module equivalent to a restricted module. -/
theorem descent_ker [Module R M] [IsScalarTower A R M] (e : M ≃ₗ[A] N) :
    RingHom.ker (algebraMap A R) ≤ Module.annihilator A N := by
  intro a ha
  change algebraMap A R a = 0 at ha
  apply Module.mem_annihilator.mpr
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [← e.map_smul, ← IsScalarTower.algebraMap_smul R a x, ha, zero_smul, map_zero]

end BMSZ.Theory.LeviExtension.Effective

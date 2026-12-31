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

/-- Mapping the ideal in two steps agrees with direct extension. -/
theorem descent_ideal [IsScalarTower A R B] (I : Ideal A) :
    ((I.map (algebraMap A R)).map (algebraMap R B)) = I.map (algebraMap A B) := by
  rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq A R B]

end BMSZ.Theory.LeviExtension.Effective

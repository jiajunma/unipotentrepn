import Mathlib.RingTheory.QuotSMulTop
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.TensorProduct.Tower
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.AffineLayerBasis
import CombUnipotent.LeviExtension.DescentLayerPower

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment BMSZ.Orbit.Eigenflag Module
open scoped TensorProduct Pointwise

variable {A R B M N : Type} [CommRing A] [CommRing R] [CommRing B]
    [Algebra A R] [Algebra R B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- Orbit powers of a mapped ideal are computed in the smaller ring. -/
theorem descent_orbit [Module R M] [IsScalarTower A R M] (I : Ideal A) (i : ℕ) :
    orbit_power A M (I.map (algebraMap A R)) i = power M I i := by
  exact descent_power (R := R) (M := M) I i

end BMSZ.Theory.LeviExtension.Effective

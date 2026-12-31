import Mathlib.RingTheory.QuotSMulTop
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.TensorProduct.Tower
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.AffineLayerBasis
import CombUnipotent.LeviExtension.DescentLayerParameter

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment BMSZ.Orbit.Eigenflag Module
open scoped TensorProduct Pointwise

variable {A R B M N : Type} [CommRing A] [CommRing R] [CommRing B]
    [Algebra A R] [Algebra R B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    {S : Type} [CommRing S]

/-- The time parameter in the fixed chart is the direct image. -/
theorem fibre_fixed_time (J : Ideal B) (t : A) :
    algebraMap B (B ⧸ J) (algebraMap A B t) = algebraMap A (B ⧸ J) t := by exact descent_parameter (A := A) (R := B) (B := B ⧸ J) t

end BMSZ.Theory.LeviExtension.Effective

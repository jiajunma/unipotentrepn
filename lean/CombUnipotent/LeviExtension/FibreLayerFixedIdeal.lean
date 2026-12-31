import Mathlib.RingTheory.QuotSMulTop
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.TensorProduct.Tower
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.AffineLayerBasis
import CombUnipotent.LeviExtension.DescentLayerIdeal

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment BMSZ.Orbit.Eigenflag Module
open scoped TensorProduct Pointwise

variable {A R B M N : Type} [CommRing A] [CommRing R] [CommRing B]
    [Algebra A R] [Algebra R B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    {S : Type} [CommRing S]

/-- The support ideal in the fixed chart is the direct extension. -/
theorem fibre_fixed_ideal (J : Ideal B) (I : Ideal A) :
    ((I.map (algebraMap A B)).map (algebraMap B (B ⧸ J))) =
      I.map (algebraMap A (B ⧸ J)) := by
  exact descent_ideal (A := A) (R := B) (B := B ⧸ J) I

end BMSZ.Theory.LeviExtension.Effective

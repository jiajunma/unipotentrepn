import Mathlib.RingTheory.QuotSMulTop
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.TensorProduct.Tower
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.AffineLayerBasis
import CombUnipotent.LeviExtension.DescentLayerReduction

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment BMSZ.Orbit.Eigenflag Module
open scoped TensorProduct Pointwise

variable {A R B M N : Type} [CommRing A] [CommRing R] [CommRing B]
    [Algebra A R] [Algebra R B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- An equivalence of restricted modules descends to the two special fibres. -/
theorem descent_fibre [Module R M] [IsScalarTower A R M] (e : M ≃ₗ[A] N) (t : A) :
    Nonempty ((QuotSMulTop (algebraMap A R t) M) ≃ₗ[A] (QuotSMulTop t N)) := by
  obtain ⟨d⟩ := descent_reduction (R := R) (M := M) t
  exact ⟨d.trans (QuotSMulTop.congr t e)⟩

end BMSZ.Theory.LeviExtension.Effective

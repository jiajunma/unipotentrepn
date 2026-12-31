import Mathlib.RingTheory.QuotSMulTop
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.TensorProduct.Tower
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.AffineLayerBasis
import CombUnipotent.LeviExtension.DescentLayerTime

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment BMSZ.Orbit.Eigenflag Module
open scoped TensorProduct Pointwise

variable {A R B M N : Type} [CommRing A] [CommRing R] [CommRing B]
    [Algebra A R] [Algebra R B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- Taking the special fibre commutes with restriction of scalars. -/
theorem descent_reduction [Module R M] [IsScalarTower A R M] (t : A) :
    Nonempty ((QuotSMulTop (algebraMap A R t) M) ≃ₗ[A] (QuotSMulTop t M)) := by
  exact ⟨Submodule.quotEquivOfEq
    (((algebraMap A R t) • (⊤ : Submodule R M)).restrictScalars A)
    (t • (⊤ : Submodule A M))
    (descent_time (A := A) (M := M) (R := R) t)⟩

end BMSZ.Theory.LeviExtension.Effective

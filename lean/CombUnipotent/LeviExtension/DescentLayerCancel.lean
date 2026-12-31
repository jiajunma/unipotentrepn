import Mathlib.RingTheory.QuotSMulTop
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.TensorProduct.Tower
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.AffineLayerBasis
import CombUnipotent.LeviExtension.DescentLayerTransport

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment BMSZ.Orbit.Eigenflag Module
open scoped TensorProduct Pointwise

variable {A R B M N : Type} [CommRing A] [CommRing R] [CommRing B]
    [Algebra A R] [Algebra R B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- Cancel the intermediate tensor in the special layer over the larger ring. -/
theorem descent_cancel [IsScalarTower A R B] (s : B) (K : Ideal B) (i : ℕ) :
    Nonempty ((Layer (QuotSMulTop s (B ⊗[R] (R ⊗[A] N))) K i) ≃ₗ[B]
      (Layer (QuotSMulTop s (B ⊗[A] N)) K i)) := by
  exact descent_transport (A := B) (M := B ⊗[R] (R ⊗[A] N))
    (N := B ⊗[A] N) (TensorProduct.AlgebraTensorModule.cancelBaseChange A R B B N) s K i

end BMSZ.Theory.LeviExtension.Effective

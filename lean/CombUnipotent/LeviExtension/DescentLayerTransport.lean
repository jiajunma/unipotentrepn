import Mathlib.RingTheory.QuotSMulTop
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.TensorProduct.Tower
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.AffineLayerBasis
import CombUnipotent.LeviExtension.CentralLayerLayerEquiv

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment BMSZ.Orbit.Eigenflag Module
open scoped TensorProduct Pointwise

variable {A R B M N : Type} [CommRing A] [CommRing R] [CommRing B]
    [Algebra A R] [Algebra R B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- Identify the layers after time reduction by an equivalence over the same ring. -/
theorem descent_transport (e : M ≃ₗ[A] N) (t : A) (I : Ideal A) (i : ℕ) :
    Nonempty (Layer (QuotSMulTop t M) I i ≃ₗ[A] Layer (QuotSMulTop t N) I i) := by
  exact central_layer_equiv (M := QuotSMulTop t M) (N := QuotSMulTop t N) (QuotSMulTop.congr t e) I i

end BMSZ.Theory.LeviExtension.Effective

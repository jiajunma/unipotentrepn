import Mathlib.RingTheory.QuotSMulTop
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.TensorProduct.Tower
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.AffineLayerBasis
import CombUnipotent.LeviExtension.CentralLayerFlatLayer

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment BMSZ.Orbit.Eigenflag Module
open scoped TensorProduct Pointwise

variable {A R B M N : Type} [CommRing A] [CommRing R] [CommRing B]
    [Algebra A R] [Algebra R B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- Flat completion over the image ring commutes with the special layer. -/
theorem descent_completion [IsScalarTower A R B] [Module.Flat R B] (t : A) (I : Ideal A) (i : ℕ) :
    Nonempty ((B ⊗[R] (Layer (QuotSMulTop (algebraMap A R t) (R ⊗[A] N)) (I.map (algebraMap A R)) i)) ≃ₗ[B] (Layer (QuotSMulTop (algebraMap R B (algebraMap A R t)) (B ⊗[R] (R ⊗[A] N))) ((I.map (algebraMap A R)).map (algebraMap R B)) i)) := by
  exact central_flat_layer (A := R) (B := B) (M := R ⊗[A] N)
    (algebraMap A R t) (I.map (algebraMap A R)) i

end BMSZ.Theory.LeviExtension.Effective

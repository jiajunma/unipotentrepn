import Mathlib.RingTheory.QuotSMulTop
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.TensorProduct.Tower
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.AffineLayerBasis
import CombUnipotent.LeviExtension.DescentLayerAlgebraic
import CombUnipotent.LeviExtension.DescentLayerTensor

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment BMSZ.Orbit.Eigenflag Module
open scoped TensorProduct Pointwise

variable {A R B M N : Type} [CommRing A] [CommRing R] [CommRing B]
    [Algebra A R] [Algebra R B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- Compute each layer on the translated quotient ring without flatness. -/
theorem descent_image (hs : Function.Surjective (algebraMap A R)) (hk : RingHom.ker (algebraMap A R) ≤ Module.annihilator A N) (t : A) (I : Ideal A) (i : ℕ) :
    Nonempty ((R ⊗[A] (Layer (QuotSMulTop t N) I i)) ≃ₗ[R] (Layer (QuotSMulTop (algebraMap A R t) (R ⊗[A] N)) (I.map (algebraMap A R)) i)) := by
  obtain ⟨e⟩ := descent_algebraic hs hk t I i
  exact descent_tensor (A := A) (R := R)
    (M := Layer (QuotSMulTop (algebraMap A R t) (R ⊗[A] N)) (I.map (algebraMap A R)) i)
    (N := Layer (QuotSMulTop t N) I i) hs e

end BMSZ.Theory.LeviExtension.Effective

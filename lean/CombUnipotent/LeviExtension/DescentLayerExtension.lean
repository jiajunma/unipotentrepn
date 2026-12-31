import Mathlib.RingTheory.QuotSMulTop
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.TensorProduct.Tower
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.AffineLayerBasis
import CombUnipotent.LeviExtension.DescentLayerImage

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment BMSZ.Orbit.Eigenflag Module
open scoped TensorProduct Pointwise

variable {A R B M N : Type} [CommRing A] [CommRing R] [CommRing B]
    [Algebra A R] [Algebra R B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- Base change the layer equivalence along the completion. -/
theorem descent_extension [IsScalarTower A R B]
    (hs : Function.Surjective (algebraMap A R))
    (hk : RingHom.ker (algebraMap A R) ≤ Module.annihilator A N)
    (t : A) (I : Ideal A) (i : ℕ) :
    Nonempty ((B ⊗[A] (Layer (QuotSMulTop t N) I i)) ≃ₗ[B]
      (B ⊗[R] (Layer (QuotSMulTop (algebraMap A R t) (R ⊗[A] N)) (I.map (algebraMap A R)) i))) := by
  obtain ⟨e⟩ := descent_image (N := N) hs hk t I i
  exact ⟨(TensorProduct.AlgebraTensorModule.cancelBaseChange A R B B
    (Layer (QuotSMulTop t N) I i)).symm.trans (LinearEquiv.baseChange R B _ _ e)⟩

end BMSZ.Theory.LeviExtension.Effective

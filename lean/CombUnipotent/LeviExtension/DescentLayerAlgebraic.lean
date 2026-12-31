import Mathlib.RingTheory.QuotSMulTop
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.TensorProduct.Tower
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.AffineLayerBasis
import CombUnipotent.LeviExtension.ParameterDescentTensor
import CombUnipotent.LeviExtension.DescentLayerSpecial

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment BMSZ.Orbit.Eigenflag Module
open scoped TensorProduct Pointwise

variable {A R B M N : Type} [CommRing A] [CommRing R] [CommRing B]
    [Algebra A R] [Algebra R B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- The layers on the image ring have the original restricted scalar structure. -/
theorem descent_algebraic (hs : Function.Surjective (algebraMap A R)) (hk : RingHom.ker (algebraMap A R) ≤ Module.annihilator A N) (t : A) (I : Ideal A) (i : ℕ) : Nonempty ((Layer (QuotSMulTop (algebraMap A R t) (R ⊗[A] N)) (I.map (algebraMap A R)) i) ≃ₗ[A] (Layer (QuotSMulTop t N) I i)) := by
  obtain ⟨e⟩ := parameter_descent_tensor (M := N) hs hk
  exact descent_special (A := A) (R := R) (M := R ⊗[A] N) (N := N) e t I i

end BMSZ.Theory.LeviExtension.Effective

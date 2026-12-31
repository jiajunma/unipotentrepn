import Mathlib.RingTheory.QuotSMulTop
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.TensorProduct.Tower
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.AffineLayerBasis
import CombUnipotent.LeviExtension.ParameterCompleteQuotient
import CombUnipotent.LeviExtension.DescentLayerSpecial

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment BMSZ.Orbit.Eigenflag Module
open scoped TensorProduct Pointwise

variable {A R B M N : Type} [CommRing A] [CommRing R] [CommRing B]
    [Algebra A R] [Algebra R B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- Restricting the Cartan quotient retains each completed layer. -/
theorem descent_fixed (J : Ideal B) (hJ : J ≤ Module.annihilator B (B ⊗[A] N)) (t : A) (I : Ideal A) (i : ℕ) :
    Nonempty ((Layer (QuotSMulTop (algebraMap B (B ⧸ J) (algebraMap A B t)) ((B ⧸ J) ⊗[A] N)) ((I.map (algebraMap A B)).map (algebraMap B (B ⧸ J))) i) ≃ₗ[B] (Layer (QuotSMulTop (algebraMap A B t) (B ⊗[A] N)) (I.map (algebraMap A B)) i)) := by
  obtain ⟨e⟩ := parameter_complete_quotient (M := N) (A := A) (B := B) (J := J) hJ
  exact descent_special (A := B) (R := B ⧸ J) (M := (B ⧸ J) ⊗[A] N) (N := B ⊗[A] N) e (algebraMap A B t) (I.map (algebraMap A B)) i

end BMSZ.Theory.LeviExtension.Effective

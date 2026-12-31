import Mathlib.RingTheory.QuotSMulTop
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.TensorProduct.Tower
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.AffineLayerBasis
import CombUnipotent.LeviExtension.DescentLayerIdeal
import CombUnipotent.LeviExtension.DescentLayerParameter
import CombUnipotent.LeviExtension.DescentLayerCancel

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment BMSZ.Orbit.Eigenflag Module
open scoped TensorProduct Pointwise

variable {A R B M N : Type} [CommRing A] [CommRing R] [CommRing B]
    [Algebra A R] [Algebra R B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- Identify the layer for the repeated extension with the direct layer. -/
theorem descent_composite [IsScalarTower A R B] (t : A) (I : Ideal A) (i : ℕ) : Nonempty ((Layer (QuotSMulTop (algebraMap R B (algebraMap A R t)) (B ⊗[R] (R ⊗[A] N))) ((I.map (algebraMap A R)).map (algebraMap R B)) i) ≃ₗ[B] (Layer (QuotSMulTop (algebraMap A B t) (B ⊗[A] N)) (I.map (algebraMap A B)) i)) := by
  rw [descent_ideal (R := R) (B := B) I, descent_parameter (R := R) (B := B) t]
  exact descent_cancel (A := A) (R := R) (B := B) (N := N)
    (algebraMap A B t) (I.map (algebraMap A B)) i

end BMSZ.Theory.LeviExtension.Effective

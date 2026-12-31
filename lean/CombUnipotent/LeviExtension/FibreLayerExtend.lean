import Mathlib.RingTheory.QuotSMulTop
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.TensorProduct.Tower
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.AffineLayerBasis

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment BMSZ.Orbit.Eigenflag Module
open scoped TensorProduct Pointwise

variable {A R B M N : Type} [CommRing A] [CommRing R] [CommRing B]
    [Algebra A R] [Algebra R B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    {S : Type} [CommRing S]

/-- A basis of a restricted module transports across a linear equivalence. -/
theorem fibre_extend [Algebra S A] [Module S M] [Module S N] [IsScalarTower S A M] [IsScalarTower S A N] (e : M ≃ₗ[A] N) (d : ℕ) (hb : Nonempty (Basis (Fin d) S M)) : Nonempty (Basis (Fin d) S N) := by
  obtain ⟨b⟩ := hb
  exact ⟨b.map (e.restrictScalars S)⟩

end BMSZ.Theory.LeviExtension.Effective

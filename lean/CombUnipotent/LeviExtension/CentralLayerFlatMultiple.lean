import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Module.Submodule.Equiv
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.AffineLayerBasis
import CombUnipotent.LeviExtension.CentralLayerQuotient
import CombUnipotent.LeviExtension.CentralLayerMultiple

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment BMSZ.Orbit.Eigenflag Module
open scoped TensorProduct Pointwise

variable {A B M N : Type} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- Flat extension of a quotient by an ideal multiple. -/
theorem central_flat_multiple [Module.Flat A B] (I : Ideal A) :
    Nonempty ((B ⊗[A] (M ⧸ multiple M I)) ≃ₗ[B]
      ((B ⊗[A] M) ⧸ multiple (B ⊗[A] M) (I.map (algebraMap A B)))) := by
  have h := central_quotient (B := B) (M := M) (multiple M I)
  rw [central_multiple (B := B) (M := M) I] at h
  exact h

end BMSZ.Theory.LeviExtension.Effective

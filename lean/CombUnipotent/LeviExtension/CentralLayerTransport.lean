import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Module.Submodule.Equiv
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.AffineLayerBasis
import CombUnipotent.LeviExtension.CentralLayerMapMultiple

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment BMSZ.Orbit.Eigenflag Module
open scoped TensorProduct Pointwise

variable {A B M N : Type} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- Transport the quotient by the ideal multiple along an equivalence. -/
theorem central_transport (e : M ≃ₗ[A] N) (I : Ideal A) :
    Nonempty ((M ⧸ multiple M I) ≃ₗ[A] (N ⧸ multiple N I)) := by
  exact ⟨Submodule.Quotient.equiv (multiple M I) (multiple N I) e
    (central_map_multiple e.toLinearMap e.surjective I)⟩

end BMSZ.Theory.LeviExtension.Effective

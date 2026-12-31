import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Module.Submodule.Equiv
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.AffineLayerBasis
import CombUnipotent.LeviExtension.CentralLayerSpans

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment BMSZ.Orbit.Eigenflag Module
open scoped TensorProduct Pointwise

variable {A B M N : Type} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- The image of the tensor extension of an ideal multiple is the extended ideal multiple. -/
theorem central_product (I : Ideal A) (P : Submodule A M) :
    (I • P).baseChange B = (I.map (algebraMap A B)) • P.baseChange B := by
  simpa only [Ideal.span_eq, Submodule.span_eq] using
    (central_spans (M := M) (B := B) (I : Set A) (P : Set M))

end BMSZ.Theory.LeviExtension.Effective

import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Module.Submodule.Equiv
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.AffineLayerBasis
import CombUnipotent.LeviExtension.CentralLayerPointImage

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment BMSZ.Orbit.Eigenflag Module
open scoped TensorProduct Pointwise

variable {A B M N : Type} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- Scalar extension preserves the ideal multiple of a span. -/
theorem central_spans (S : Set A) (T : Set M) :
    (Ideal.span S • Submodule.span A T).baseChange B =
      (Ideal.span S).map (algebraMap A B) • (Submodule.span A T).baseChange B := by
  rw [Submodule.span_smul_span, Submodule.baseChange_span, central_point_image,
    Ideal.map_span, Submodule.baseChange_span]
  exact (Submodule.span_smul_span _ _).symm

end BMSZ.Theory.LeviExtension.Effective

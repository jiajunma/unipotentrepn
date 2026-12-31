import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Module.Submodule.Equiv
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.AffineLayerBasis
import CombUnipotent.LeviExtension.CentralLayerProduct

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment BMSZ.Orbit.Eigenflag Module
open scoped TensorProduct Pointwise

variable {A B M N : Type} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- The image of a scalar multiple is the multiple by the image of the scalar. -/
theorem central_time (t : A) (P : Submodule A M) : (t • P).baseChange B = (algebraMap A B t) • P.baseChange B := by
  rw [← Submodule.ideal_span_singleton_smul t P, central_product,
    Ideal.map_span, Set.image_singleton,
    Submodule.ideal_span_singleton_smul]

end BMSZ.Theory.LeviExtension.Effective

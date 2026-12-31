import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Module.Submodule.Equiv
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.AffineLayerBasis

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment BMSZ.Orbit.Eigenflag Module
open scoped TensorProduct Pointwise

variable {A B M N : Type} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- A surjective map takes the entire module to its target. -/
theorem central_top (f : M →ₗ[A] N) (hf : Function.Surjective f) : (⊤ : Submodule A M).map f = ⊤ := by
  rw [Submodule.map_top]
  exact LinearMap.range_eq_top.mpr hf

end BMSZ.Theory.LeviExtension.Effective

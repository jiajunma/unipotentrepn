import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Module.Submodule.Equiv
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.AffineLayerBasis
import CombUnipotent.LeviExtension.CentralLayerTop

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment BMSZ.Orbit.Eigenflag Module
open scoped TensorProduct Pointwise

variable {A B M N : Type} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- A surjective linear map sends each ideal power onto the corresponding power. -/
theorem central_map_power (f : M →ₗ[A] N) (hf : Function.Surjective f) (I : Ideal A) (i : ℕ) :
    (power M I i).map f = power N I i := by
  unfold power
  rw [Submodule.map_smul'', central_top f hf]

end BMSZ.Theory.LeviExtension.Effective

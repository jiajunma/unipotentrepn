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

/-- Formation of each ideal power as a submodule image commutes with extension. -/
theorem central_power (I : Ideal A) (i : ℕ) :
    (power M I i).baseChange B = power (B ⊗[A] M) (I.map (algebraMap A B)) i := by
  unfold power
  rw [central_product, Ideal.map_pow, Submodule.baseChange_top]

end BMSZ.Theory.LeviExtension.Effective

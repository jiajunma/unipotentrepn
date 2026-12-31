import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Module.Submodule.Equiv
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.AffineLayerBasis
import CombUnipotent.LeviExtension.CentralLayerMapPower
import CombUnipotent.LeviExtension.CentralLayerTransport

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment BMSZ.Orbit.Eigenflag Module
open scoped TensorProduct Pointwise

variable {A B M N : Type} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- Transport the actual successive ideal layers along an equivalence. -/
theorem central_layer_equiv (e : M ≃ₗ[A] N) (I : Ideal A) (i : ℕ) :
    Nonempty (Layer M I i ≃ₗ[A] Layer N I i) := by
  exact central_transport (e.ofSubmodules (power M I i) (power N I i)
    (central_map_power e.toLinearMap e.surjective I i)) I

end BMSZ.Theory.LeviExtension.Effective

import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Module.Submodule.Equiv
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.AffineLayerBasis
import CombUnipotent.LeviExtension.CentralLayerConsecutive

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment BMSZ.Orbit.Eigenflag Module
open scoped TensorProduct Pointwise

variable {A B M N : Type} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- Identify the ordinary layer restricted to the orbit ring with the quotient of consecutive orbit powers. -/
theorem central_orbit_layer {R : Type} [CommRing R] [Algebra R A] [Module R M] [IsScalarTower R A M] (I : Ideal A) (i : ℕ) :
    Nonempty ((Layer M I i) ≃ₗ[R] (orbit_power R M I i ⧸ (orbit_power R M I (i+1)).comap (orbit_power R M I i).subtype)) := by
  let P := (multiple (power M I i) I).restrictScalars R
  refine ⟨Submodule.quotEquivOfEq P
    ((orbit_power R M I (i + 1)).comap (orbit_power R M I i).subtype) ?_⟩
  ext x
  change x ∈ multiple (power M I i) I ↔ x.val ∈ power M I (i + 1)
  exact multiple_mem (M := M) (I := I) i x

end BMSZ.Theory.LeviExtension.Effective

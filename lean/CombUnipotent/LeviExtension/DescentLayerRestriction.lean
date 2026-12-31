import Mathlib.RingTheory.QuotSMulTop
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.TensorProduct.Tower
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.AffineLayerBasis
import CombUnipotent.LeviExtension.CentralLayerOrbitLayer
import CombUnipotent.LeviExtension.CentralLayerConsecutive
import CombUnipotent.LeviExtension.DescentLayerOrbit

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment BMSZ.Orbit.Eigenflag Module
open scoped TensorProduct Pointwise

variable {A R B M N : Type} [CommRing A] [CommRing R] [CommRing B]
    [Algebra A R] [Algebra R B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- The layer of an extended ideal restricts to the layer before extension. -/
theorem descent_restriction [Module R M] [IsScalarTower A R M] (I : Ideal A) (i : ℕ) :
    Nonempty ((Layer M (I.map (algebraMap A R)) i) ≃ₗ[A] (Layer M I i)) := by
  have h := central_orbit_layer (R := A) (A := R) (M := M) (I.map (algebraMap A R)) i
  rw [descent_orbit (R := R) (M := M) I i,
    descent_orbit (R := R) (M := M) I (i + 1)] at h
  rw [← central_consecutive (M := M) I i] at h
  exact h

end BMSZ.Theory.LeviExtension.Effective

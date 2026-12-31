import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Module.Submodule.Equiv
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.AffineLayerBasis
import CombUnipotent.LeviExtension.CentralLayerPower

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment BMSZ.Orbit.Eigenflag Module
open scoped TensorProduct Pointwise

variable {A B M N : Type} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- The extended power module identifies with the power after flat extension. -/
theorem central_flat_power [Module.Flat A B] (I : Ideal A) (i : ℕ) :
    Nonempty ((B ⊗[A] ↥(power M I i)) ≃ₗ[B]
      ↥(power (B ⊗[A] M) (I.map (algebraMap A B)) i)) := by
  rw [← central_power (M := M) (B := B) I i]
  exact ⟨Submodule.toBaseChange.toLinearEquiv B (power M I i)⟩

end BMSZ.Theory.LeviExtension.Effective

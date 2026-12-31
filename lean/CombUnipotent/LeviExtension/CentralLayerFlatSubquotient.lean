import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Module.Submodule.Equiv
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.AffineLayerBasis
import CombUnipotent.LeviExtension.CentralLayerFlatMultiple
import CombUnipotent.LeviExtension.CentralLayerFlatPower
import CombUnipotent.LeviExtension.CentralLayerTransport

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment BMSZ.Orbit.Eigenflag Module
open scoped TensorProduct Pointwise

variable {A B M N : Type} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- Flat extension of every successive ideal quotient. -/
theorem central_flat_subquotient [Module.Flat A B] (I : Ideal A) (i : ℕ) :
    Nonempty ((B ⊗[A] (Layer M I i)) ≃ₗ[B] Layer (B ⊗[A] M) (I.map (algebraMap A B)) i) := by
  obtain ⟨e₁⟩ := central_flat_multiple (M := ↥(power M I i)) (B := B) I
  obtain ⟨e₂⟩ := central_flat_power (M := M) (B := B) I i
  obtain ⟨e₃⟩ := central_transport (A := B) (M := B ⊗[A] ↥(power M I i)) (N := ↥(power (B ⊗[A] M) (I.map (algebraMap A B)) i)) e₂ (I.map (algebraMap A B))
  exact ⟨e₁.trans e₃⟩

end BMSZ.Theory.LeviExtension.Effective

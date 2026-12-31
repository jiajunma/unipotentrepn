import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Module.Submodule.Equiv
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.AffineLayerBasis
import CombUnipotent.LeviExtension.CentralLayerFlatSubquotient
import CombUnipotent.LeviExtension.CentralLayerSpecial
import CombUnipotent.LeviExtension.CentralLayerLayerEquiv

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment BMSZ.Orbit.Eigenflag Module
open scoped TensorProduct Pointwise

variable {A B M N : Type} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- Take powers after reducing modulo time and then extend each layer flatly. -/
theorem central_flat_layer [Module.Flat A B] (t : A) (I : Ideal A) (i : ℕ) :
    Nonempty ((B ⊗[A] (Layer (M ⧸ (t • (⊤ : Submodule A M))) I i)) ≃ₗ[B] Layer ((B ⊗[A] M) ⧸ ((algebraMap A B t) • (⊤ : Submodule B (B ⊗[A] M)))) (I.map (algebraMap A B)) i) := by
  obtain ⟨e₁⟩ := central_flat_subquotient (B := B)
    (M := M ⧸ (t • (⊤ : Submodule A M))) I i
  obtain ⟨e⟩ := central_special (M := M) (B := B) t
  obtain ⟨e₂⟩ := central_layer_equiv (A := B) e
    (I.map (algebraMap A B)) i
  exact ⟨e₁.trans e₂⟩

end BMSZ.Theory.LeviExtension.Effective

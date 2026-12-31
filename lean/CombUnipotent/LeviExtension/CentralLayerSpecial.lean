import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Module.Submodule.Equiv
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.AffineLayerBasis
import CombUnipotent.LeviExtension.CentralLayerQuotient
import CombUnipotent.LeviExtension.CentralLayerTime

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment BMSZ.Orbit.Eigenflag Module
open scoped TensorProduct Pointwise

variable {A B M N : Type} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- Flat base change of the special fibre agrees with reduction after extension. -/
theorem central_special [Module.Flat A B] (t : A) :
    Nonempty ((B ⊗[A] (M ⧸ (t • (⊤ : Submodule A M)))) ≃ₗ[B]
      ((B ⊗[A] M) ⧸ ((algebraMap A B t) • (⊤ : Submodule B (B ⊗[A] M))))) := by
  obtain ⟨e⟩ := central_quotient (M := M) (B := B) (t • (⊤ : Submodule A M))
  have hh : (t • (⊤ : Submodule A M)).baseChange B =
      (algebraMap A B t) • (⊤ : Submodule B (B ⊗[A] M)) := by
    rw [central_time (M := M) (B := B) t (⊤ : Submodule A M),
      Submodule.baseChange_top]
  exact ⟨e.trans (Submodule.quotEquivOfEq _ _ hh)⟩

end BMSZ.Theory.LeviExtension.Effective

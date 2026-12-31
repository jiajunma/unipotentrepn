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

/-- A flat scalar extension identifies the quotient by the extended submodule. -/
theorem central_quotient [Module.Flat A B] (P : Submodule A M) :
    Nonempty ((B ⊗[A] (M ⧸ P)) ≃ₗ[B] ((B ⊗[A] M) ⧸ P.baseChange B)) := by
  have hs : Function.Surjective (P.mkQ.baseChange B) :=
    LinearMap.baseChange_surjective B P.mkQ_surjective
  have hk : LinearMap.ker (P.mkQ.baseChange B) = P.baseChange B := by
    rw [LinearMap.ker_baseChange B P.mkQ, Submodule.ker_mkQ]
  exact ⟨(LinearMap.quotKerEquivOfSurjective _ hs).symm.trans
    (Submodule.quotEquivOfEq _ _ hk)⟩

end BMSZ.Theory.LeviExtension.Effective

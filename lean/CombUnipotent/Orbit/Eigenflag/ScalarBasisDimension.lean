import CombUnipotent.Orbit.Eigenflag.ScalarBasis
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # The rank after moving to the generic point of the slice -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module

variable {R S M L ι : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup L] [Module S L]
    [IsNoetherianRing R] [Module.Finite R M] [Fintype ι]
    {I : Ideal R} {s : R}
open scoped TensorProduct

/-- This works for any map to a field. For a completed branch the map first
kills the orbit parameters and then inverts the remaining scalar. -/
theorem scalar_basis_dimension (K : Type*) [Field K] [Algebra R K]
    (q : R →+* S) (hq : Function.Surjective q)
    (hq0 : ∀ x, q x = 0 ↔ s ∣ x)
    (hs : s ∈ I) (hi : I ≤ Ideal.jacobson ⊥)
    (hr : ∀ y : M, s • y = 0 → y = 0)
    (red : M →+ L) (hsm : ∀ a y, red (a • y) = q a • red y)
    (hker : ∀ y, red y = 0 ↔ ∃ z, y = s • z)
    (b : Basis ι S L) (v : ι → M) (hv : ∀ i, red (v i) = b i) :
    finrank K (K ⊗[R] M) = Fintype.card ι := by
  obtain ⟨B,_⟩ := scalar_basis q hq hq0 hs hi hr red hsm hker b v hv
  exact finrank_eq_card_basis (B.baseChange K)

end BMSZ.Orbit.Eigenflag

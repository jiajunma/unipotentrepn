import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Algebra.Pi
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Adding dimensions on a finite product -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module

/-- Transport the dimension across the splitting and sum over the index set. -/
theorem graph_product_dimension {K ι M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (p : ι → End K M) [Fintype ι] [FiniteDimensional K M]
    (e : M ≃ₗ[K] (∀ i, (p i).range)) :
  finrank K M = ∑ i, finrank K (p i).range := by
  rw [e.finrank_eq]
  exact Module.finrank_pi_fintype (M := fun i ↦ (p i).range) K

end BMSZ.Orbit.Eigenflag

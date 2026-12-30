import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Algebra.Pi
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # The sum of the coordinate idempotents -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module

/-- The sum gives the unit, even when the product algebra is the zero ring. -/
theorem graph_projector_sum {K ι M : Type*} [Field K] [AddCommGroup M] [Module K M] [DecidableEq ι]
    (a : (ι → K) →ₐ[K] End K M) [Fintype ι] :
  ∑ i : ι, a (Pi.single i 1) = 1 := by
  rw [← map_sum, ← map_one a]
  apply congrArg a
  funext k
  simp [Finset.sum_apply, Pi.single_apply]

end BMSZ.Orbit.Eigenflag

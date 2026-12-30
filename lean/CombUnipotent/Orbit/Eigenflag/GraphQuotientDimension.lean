import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Algebra.Pi
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # The dimension of an individual factor -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module

/-- The quotient by the complementary idempotent has the dimension of the image. -/
theorem graph_quotient_dimension {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (p : End K M) (h : LinearMap.ker p = LinearMap.range (1-p)) :
  finrank K (M ⧸ LinearMap.range (1-p)) = finrank K (LinearMap.range p) := by
  rw [← h]
  exact (LinearMap.quotKerEquivRange p).finrank_eq

end BMSZ.Orbit.Eigenflag

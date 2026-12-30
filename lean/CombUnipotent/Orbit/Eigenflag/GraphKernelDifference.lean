import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Algebra.Pi
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # The complementary idempotent -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module

/-- The kernel is the image of the complementary projector. -/
theorem graph_kernel_difference {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (p : End K M) (h : p * p = p) :
  LinearMap.ker p = LinearMap.range (1 - p) := by
  have hp (x : M) : p (p x) = p x := DFunLike.congr_fun h x
  apply le_antisymm
  · intro x hx
    refine ⟨x, ?_⟩
    have hx' : p x = 0 := LinearMap.mem_ker.mp hx
    change x - p x = x
    rw [hx', sub_zero]
  · intro x hx
    rcases hx with ⟨y, rfl⟩
    apply LinearMap.mem_ker.mpr
    change p (y - p y) = 0
    rw [map_sub, hp y, sub_self]

end BMSZ.Orbit.Eigenflag

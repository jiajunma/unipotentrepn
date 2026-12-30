import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Algebra.Pi
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Joint injectivity of the coordinate maps -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module

/-- Summing the projections recovers every vector. -/
theorem graph_projector_injective {K ι M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (p : ι → End K M) [Fintype ι]
    (h : ∑ i, p i = 1) :
  Function.Injective (LinearMap.pi fun i ↦ (p i).rangeRestrict) := by
  intro x y hxy
  have hxy' (i : ι) : p i x = p i y :=
    congrArg (Subtype.val : (p i).range → M) (congrFun hxy i)
  have he (z : M) : (∑ i, p i z) = z := by
    rw [← LinearMap.sum_apply, h]
    rfl
  calc
    x = ∑ i, p i x := (he x).symm
    _ = ∑ i, p i y := Finset.sum_congr rfl (fun i _ ↦ hxy' i)
    _ = y := he y

end BMSZ.Orbit.Eigenflag

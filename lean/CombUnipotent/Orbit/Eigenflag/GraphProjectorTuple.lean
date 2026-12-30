import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Algebra.Pi
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Lifting a tuple in the images -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module

/-- The sum of the inclusions of the coordinates has the prescribed images. -/
theorem graph_projector_tuple {K ι M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (p : ι → End K M) [DecidableEq ι] [Fintype ι]
    (h : ∀ i j, p i * p j = if i = j then p i else 0)
    (v : ∀ i, (p i).range) (i : ι) :
  p i (∑ j, (v j).val) = (v i).val := by
  rw [map_sum, Finset.sum_eq_single i]
  · obtain ⟨y, hy⟩ := (v i).property
    rw [← hy]
    have hii := h i i
    rw [if_pos rfl] at hii
    exact DFunLike.congr_fun hii y
  · intro j _ hji
    obtain ⟨y, hy⟩ := (v j).property
    rw [← hy]
    have hij := h i j
    rw [if_neg (Ne.symm hji)] at hij
    exact DFunLike.congr_fun hij y
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

end BMSZ.Orbit.Eigenflag

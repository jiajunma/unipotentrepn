import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Algebra.Pi
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # The orthogonal idempotents on a finite product -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module

/-- The product of distinct coordinate idempotents vanishes. Each one squares to itself. -/
theorem graph_projector_mul {K ι M : Type*} [Field K] [AddCommGroup M] [Module K M] [DecidableEq ι]
    (a : (ι → K) →ₐ[K] End K M) (i j : ι) :
  a (Pi.single i 1) * a (Pi.single j 1) =
      if i = j then a (Pi.single i 1) else 0 := by
  rw [← map_mul]
  by_cases h : i = j
  · subst j
    rw [if_pos rfl]
    apply congrArg a
    funext k
    by_cases hk : k = i
    · subst k
      simp [Pi.mul_apply, Pi.single_apply]
    · simp [Pi.mul_apply, Pi.single_apply, hk, Ne.symm hk]
  · rw [if_neg h, ← map_zero a]
    apply congrArg a
    funext k
    by_cases hk : k = i
    · subst k
      simp [Pi.mul_apply, Pi.single_apply, h, Ne.symm h]
    · simp [Pi.mul_apply, Pi.single_apply, hk, Ne.symm hk]

end BMSZ.Orbit.Eigenflag

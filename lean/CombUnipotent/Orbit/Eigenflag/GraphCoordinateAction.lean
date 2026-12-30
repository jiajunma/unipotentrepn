import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Algebra.Pi
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # The action of the product on a single factor -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module

/-- Only the coordinate of the given branch acts on its image. -/
theorem graph_coordinate_action {K ι M : Type*} [Field K] [AddCommGroup M] [Module K M] [DecidableEq ι]
    (a : (ι → K) →ₐ[K] End K M) (i : ι) (b : ι → K) :
  a (Pi.single i 1) * a b = b i • a (Pi.single i 1) := by
  rw [← map_mul, ← map_smul]
  apply congrArg a
  funext j
  by_cases h : j = i
  · subst h
    simp [Pi.mul_apply, Pi.single_apply, Pi.smul_apply, smul_eq_mul]
  · have h' : i ≠ j := Ne.symm h
    simp [Pi.mul_apply, Pi.single_apply, Pi.smul_apply, smul_eq_mul, h, h']

end BMSZ.Orbit.Eigenflag

import CombUnipotent.Annihilator.SeriesSignCube
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! # Distinguishing sign data and residual characters

Leave the residual test variable free when projecting to a sign monomial.
A finite number of assignments may contribute to the same coefficient.
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open scoped Classical

variable {ι κ V τ : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]

/-- The sum over all assignments realizing a given monomial. -/
def probeWeight (A : Finset ι) (u : Finset κ) (F : κ → Finset ι) (w : κ → ℂ) : ℂ :=
  ∑ k ∈ u, if A = F k then w k else 0

/-- The sign projection with values in the functions on residual tests. -/
def probeMap (A : Finset ι) (T : τ → (ι → Bool) → V →ₗ[ℂ] ℂ) : V →ₗ[ℂ] (τ → ℂ) :=
  LinearMap.pi (fun t ↦ cubeTest A (T t))

end BMSZ.Counting.Continuation.AV.Packet

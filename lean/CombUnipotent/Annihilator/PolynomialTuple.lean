import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Polynomial testing of a tuple of vectors
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.StringOperator
open Module Polynomial
open scoped Classical

variable {I V : Type} [Fintype I] [AddCommGroup V] [Module ℂ V]

theorem polynomial_tuple (f : ℂ → I → V) (hp : ∀ i (l : Dual ℂ V), ∃ p : ℂ[X], ∀ z, p.eval z = l (f z i)) (l : Dual ℂ (I → V)) :
  ∃ p : ℂ[X], ∀ z, p.eval z = l (f z) := by
  classical
  choose p hp' using fun i => hp i (l.comp (LinearMap.single ℂ (fun _ : I => V) i))
  refine ⟨∑ i, p i, fun z => ?_⟩
  rw [Polynomial.eval_finsetSum]
  simp only [hp', LinearMap.comp_apply]
  change (∑ i, l (Pi.single i (f z i))) = l (f z)
  rw [← map_sum, Finset.univ_sum_single]

end BMSZ.Counting.Continuation.AV.StringOperator

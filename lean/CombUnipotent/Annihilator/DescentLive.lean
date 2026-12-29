import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.NormNum

/-! # A surviving simple coordinate excludes sign minus
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Jantzen
open Module
open scoped Classical

variable {k V ι : Type} [Field k] [AddCommGroup V] [Module k V] (b : Basis ι k V) (r : ι → ι) (S : Set ι)

theorem live_not_skew [CharZero k] (c : Basis ι k V) (T : V →ₗ[k] V) (hT : ∀ i, T (b i) = b (r i)) (j : ι) (hj : j ∉ S) (hv : ∀ t, t ∉ S → ∀ i, c.coord t (b i) = c.coord t (b (r i))) :
  T (c j) ≠ -c j := by
  have hmaps : (c.coord j).comp T = c.coord j := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply, hT i]
    exact (hv j hj i).symm
  have hval := congrArg (fun f : V →ₗ[k] k => f (c j)) hmaps
  have hcoord : c.coord j (T (c j)) = (1 : k) := by
    simpa [LinearMap.comp_apply] using hval
  intro hneg
  rw [hneg] at hcoord
  have hbad : (-1 : k) = 1 := by
    simpa using hcoord
  norm_num at hbad

end BMSZ.Counting.Continuation.AV.Jantzen

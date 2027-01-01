import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HeckeCanonical
import CombUnipotent.CountingProof.HOneVDescentStep
import CombUnipotent.CountingProof.HOneVBound
import CombUnipotent.CountingProof.HOneVMem

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Left descent formula for the shifted action. -/
theorem canonical_descent (i : B) (y : W) (hy : cs.length (cs.simple i * y) < cs.length y) :
    shifted cs i (canonical cs y) =
      (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : Scalars) • canonical cs y := by
  have aux : ∀ n : ℕ, ∀ y : W, cs.length y = n →
      cs.length (cs.simple i * y) < cs.length y →
      shifted cs i (canonical cs y) =
        (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : Scalars) •
          canonical cs y := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro y hlen hy'
      let x : W := cs.simple i * y
      have hsx : cs.simple i * x = y := by
        dsimp [x]
        exact cs.simple_mul_simple_cancel_left i
      have hx : cs.length x < cs.length (cs.simple i * x) := by
        rw [hsx]
        simpa [x] using hy'
      have hxn : cs.length x < n := by
        rw [← hlen]
        simpa [x] using hy'
      have hstep := canonical_descent_step cs i x hx (by
        intro z hz
        have hzlen : cs.length z < n :=
          lt_of_le_of_lt (descentSet_le cs i hz) hxn
        exact ih (cs.length z) hzlen z rfl
          ((mem_descentSet cs i x z).mp hz).2)
      rw [hsx] at hstep
      exact hstep
  exact aux (cs.length y) y rfl hy

end BMSZ.Counting.Hecke

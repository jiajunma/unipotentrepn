import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HOneVRowDown
import CombUnipotent.CountingProof.HOneVHead
import CombUnipotent.CountingProof.HOneVFall

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Constant term and negative powers at a descent. -/
theorem shifted_lower_coeff (i : B) {x : W} {f : Regular W} (hf : IsColumn cs x f)
    (hx : cs.length x < cs.length (cs.simple i * x))
    (z : W) (hz : z ≠ cs.simple i * x)
    (hd : cs.length (cs.simple i * z) < cs.length z) (n : ℤ) (hn : n ≤ 0) :
    (shifted cs i f z).coeff n = if n = 0 then (f z).coeff 1 else 0 := by
  have hzero : (f (cs.simple i * z)).coeff n = 0 :=
    shifted_strict_input cs i hf z hz n hn
  have hzx : z ≠ x := by
    intro h
    subst z
    omega
  have hsecond := monomial_negative (hf.2.2.2 z hzx) n hn
  rw [shifted_descent cs i f z hd]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hzero, hsecond, zero_add]

end BMSZ.Counting.Hecke

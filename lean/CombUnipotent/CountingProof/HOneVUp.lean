import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HOneVRowUp
import CombUnipotent.CountingProof.HOneVHead
import CombUnipotent.CountingProof.HOneVRise
import CombUnipotent.CountingProof.HOneVSZero

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Strict powers at an off-diagonal ascent. -/
theorem shifted_upper_coeff (i : B) {x : W} {f : Regular W} (hf : IsColumn cs x f) (z : W) (hz : z ≠ cs.simple i * x) (hd : ¬ cs.length (cs.simple i * z) < cs.length z) : StrictPowers (shifted cs i f z) := by
  intro n hn
  rw [shifted_ascent cs i f z hd]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  rw [shifted_strict_input cs i hf z hz n hn,
    monomial_positive (f z) (fun k hk => column_negative cs hf z k hk) n hn, add_zero]

end BMSZ.Counting.Hecke

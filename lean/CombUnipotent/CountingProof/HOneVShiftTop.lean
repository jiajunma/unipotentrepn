import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HOneVRowDown
import CombUnipotent.CountingProof.HOneVOutside

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The raised diagonal is one. -/
theorem shifted_diagonal (i : B) {x : W} {f : Regular W} (hf : IsColumn cs x f) (hx : cs.length x < cs.length (cs.simple i * x)) : shifted cs i f (cs.simple i * x) = 1 := by
  have hz : cs.length (cs.simple i * (cs.simple i * x)) <
      cs.length (cs.simple i * x) := by
    simpa only [cs.simple_mul_simple_cancel_left] using hx
  rw [shifted_descent cs i f (cs.simple i * x) hz]
  simp only [cs.simple_mul_simple_cancel_left, hf.2.1,
    column_above cs hf hx, mul_zero, add_zero]

end BMSZ.Counting.Hecke

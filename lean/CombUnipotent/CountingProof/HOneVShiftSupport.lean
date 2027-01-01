import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HOneVAscent
import CombUnipotent.CountingProof.HOneVRowDown
import CombUnipotent.CountingProof.HOneVRowUp

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Support of an ascending shifted column. -/
theorem shifted_support (cs : CoxeterSystem M W) (i : B) {x : W} {f : Regular W} (hf : IsColumn cs x f) (hx : cs.length x < cs.length (cs.simple i * x)) (z : W) (hz : ¬ BruhatLE cs z (cs.simple i * x)) : shifted cs i f z = 0 := by
  have hfz : f z = 0 := by
    apply hf.2.2.1 z
    intro hzx
    exact hz (bruhat_trans cs hzx (simple_ascent_bruhat cs i hx))
  have hfsz : f (cs.simple i * z) = 0 := by
    apply hf.2.2.1 (cs.simple i * z)
    intro h
    apply hz
    have h' := OAI.KLInvariance.Hecke.simple_mul_le_ascent cs i h hx
    simpa only [cs.simple_mul_simple_cancel_left] using h'
  by_cases hdesc : cs.length (cs.simple i * z) < cs.length z
  · rw [shifted_descent cs i f z hdesc, hfsz, hfz, mul_zero, add_zero]
  · rw [shifted_ascent cs i f z hdesc, hfsz, hfz, mul_zero, add_zero]

end BMSZ.Counting.Hecke

import CombUnipotent.CountingProof.HeckeColumn

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Strict powers at the reflected off-diagonal index. -/
theorem shifted_strict_input (i : B) {x : W} {f : Regular W} (hf : IsColumn cs x f) (z : W) (hz : z ≠ cs.simple i * x) : StrictPowers (f (cs.simple i * z)) := by
  apply hf.2.2.2
  intro h
  apply hz
  have h' := congrArg (fun w : W => cs.simple i * w) h
  simpa only [cs.simple_mul_simple_cancel_left] using h'

end BMSZ.Counting.Hecke

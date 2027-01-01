import CombUnipotent.CountingProof.HeckeInversion

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Right translation complements the descent test. -/
theorem descent_complement {b : W} (hb : cs.IsLongest b) (i : B) (z : W) :
    cs.length (cs.simple i * (z * b)) < cs.length (z * b) ↔
      ¬ cs.length (cs.simple i * z) < cs.length z := by
  rw [← mul_assoc]
  have h1 := hb.length_mul_add_length z
  have h2 := hb.length_mul_add_length (cs.simple i * z)
  have h3 := cs.length_simple_mul z i
  have hne : cs.length (cs.simple i * z) ≠ cs.length z := by
    omega
  omega

end BMSZ.Counting.Hecke

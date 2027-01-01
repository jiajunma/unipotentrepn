import CombUnipotent.CountingProof.HeckeColumn

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Read a row of the left generator. -/
theorem actLeft_entry (i : B) (f : Regular W) (z : W) :
    actLeft cs i f z = f (cs.simple i * z) +
      if cs.length (cs.simple i * z) < cs.length z then parameter * f z else 0 := by
  exact OAI.KLInvariance.Hecke.left_coeff cs parameter i f z

end BMSZ.Counting.Hecke

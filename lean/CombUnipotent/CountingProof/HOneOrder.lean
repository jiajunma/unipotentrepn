import CombUnipotent.TauCeti.GroupTheory.Coxeter.LongestElement
import CombUnipotent.KazhdanLusztig.Bruhat
import CombUnipotent.CountingProof.HOneStep

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Agreement of the two strong Bruhat orders. -/
theorem bruhat_iff (x y : W) :
    OAI.KLInvariance.BruhatLE cs x y ↔ cs.BruhatLE x y := by
  have h : OAI.KLInvariance.BruhatStep cs = cs.BruhatStep := by
    funext x y
    exact propext (bruhat_step_iff cs x y)
  unfold OAI.KLInvariance.BruhatLE CoxeterSystem.BruhatLE
  rw [h]

end BMSZ.Counting.Hecke

import CombUnipotent.TauCeti.GroupTheory.Coxeter.LongestElement
import CombUnipotent.KazhdanLusztig.Bruhat
import CombUnipotent.CountingProof.HOneOrder

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Left multiplication by a longest element reverses strong Bruhat order. -/
theorem bruhat_longest_left {b : W} (hb : cs.IsLongest b) (x y : W) :
    OAI.KLInvariance.BruhatLE cs (b * y) (b * x) ↔ OAI.KLInvariance.BruhatLE cs x y := by
  rw [bruhat_iff cs, bruhat_iff cs]
  exact hb.bruhatLE_mul_left_iff

end BMSZ.Counting.Hecke

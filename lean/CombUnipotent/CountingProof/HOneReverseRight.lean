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

/-- Right multiplication by a longest element reverses strong Bruhat order. -/
theorem bruhat_longest_right {b : W} (hb : cs.IsLongest b) (x y : W) :
    OAI.KLInvariance.BruhatLE cs (y * b) (x * b) ↔
      OAI.KLInvariance.BruhatLE cs x y := by
  simp only [bruhat_iff]
  exact hb.bruhatLE_mul_iff

end BMSZ.Counting.Hecke

import CombUnipotent.CountingProof.HeckeAction
import CombUnipotent.CountingProof.HOneRLeft

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Inversion carries a left product to the right product in the same list order. -/
theorem invertIndex_leftWord (l : List B) (v : Regular W) :
    invertIndex W (OAI.KLInvariance.Hecke.leftWord cs parameter l v) =
      OAI.KLInvariance.Hecke.rightWord cs parameter l (invertIndex W v) := by
  induction l generalizing v with
  | nil =>
      rw [OAI.KLInvariance.Hecke.leftWord_nil,
        OAI.KLInvariance.Hecke.rightWord_nil]
      simp
  | cons i l ih =>
      rw [OAI.KLInvariance.Hecke.leftWord_cons,
        OAI.KLInvariance.Hecke.rightWord_cons]
      simp only [mul_apply_eq_comp]
      change invertIndex W
          (actLeft cs i (OAI.KLInvariance.Hecke.leftWord cs parameter l v)) =
        actRight cs i (OAI.KLInvariance.Hecke.rightWord cs parameter l (invertIndex W v))
      rw [invertIndex_left (cs := cs), ih]

end BMSZ.Counting.Hecke

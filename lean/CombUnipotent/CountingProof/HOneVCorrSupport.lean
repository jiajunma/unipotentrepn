import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HOneVMem
import CombUnipotent.CountingProof.HOneVVSum

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Corrections are supported below the old index. -/
theorem correction_support (i : B) (x : W) (f : Regular W) (F : W → Regular W) (hF : ∀ z ∈ descentSet cs i x, IsColumn cs z (F z)) (w : W) (hw : ¬ BruhatLE cs w x) : correction cs i x f F w = 0 := by
  classical
  unfold correction
  rw [regular_sum_entry]
  apply Finset.sum_eq_zero
  intro z hz
  have hnot : ¬ BruhatLE cs w z := by
    intro hwz
    exact hw (bruhat_trans cs hwz ((mem_descentSet cs i x z).mp hz).1)
  rw [Finsupp.smul_apply, (hF z hz).2.2.1 w hnot, smul_zero]

end BMSZ.Counting.Hecke

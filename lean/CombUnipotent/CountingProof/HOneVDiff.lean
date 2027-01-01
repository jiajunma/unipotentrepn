import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HOneBarAdd
import CombUnipotent.CountingProof.HOneVMinus

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Bar preserves subtraction. -/
theorem bar_sub (f g : Regular W) : bar cs (f - g) = bar cs f - bar cs g := by
  rw [sub_eq_add_neg f g, bar_add cs, bar_neg cs, sub_eq_add_neg]

end BMSZ.Counting.Hecke

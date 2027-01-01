import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HOneVOne

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Negative powers vanish throughout a column. -/
theorem column_negative {x : W} {f : Regular W} (hf : IsColumn cs x f) (z : W) (n : ℤ) (hn : n < 0) : (f z).coeff n = 0 := by
  by_cases h : z = x
  · subst z
    rw [hf.2.1, scalar_one_coeff, if_neg (by omega : n ≠ 0)]
  · exact hf.2.2.2 z h n hn.le

end BMSZ.Counting.Hecke

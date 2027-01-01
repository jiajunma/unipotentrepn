import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HOneVOne

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Constant terms of a column. -/
theorem column_constant {x : W} {f : Regular W} (hf : IsColumn cs x f) (z : W) :
    (f z).coeff 0 = if x = z then 1 else 0 := by
  by_cases h : x = z
  · subst z
    rw [if_pos rfl, hf.2.1]
    simpa using scalar_one_coeff 0
  · rw [if_neg h]
    exact hf.2.2.2 z (Ne.symm h) 0 le_rfl

end BMSZ.Counting.Hecke

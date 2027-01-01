import CombUnipotent.CountingProof.HeckeColumn

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- A column vanishes above its length. -/
theorem column_above {x : W} {f : Regular W} (hf : IsColumn cs x f) {z : W} (h : cs.length x < cs.length z) : f z = 0 := by
  apply hf.2.2.1 z
  intro hzx
  exact (not_le_of_gt h) (length_le_of_bruhat cs hzx)

end BMSZ.Counting.Hecke

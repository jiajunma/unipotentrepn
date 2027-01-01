import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HeckeCanonical
import CombUnipotent.CountingProof.HOneVBarInvMul
import CombUnipotent.CountingProof.HOnePInduct
import CombUnipotent.CountingProof.HOneBarZero
import CombUnipotent.CountingProof.HOneBarOne
import CombUnipotent.CountingProof.HOneBarAdd
import CombUnipotent.CountingProof.HOneBarScale
import CombUnipotent.CountingProof.HOneRBasis

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The two involutions commute. -/
theorem invertIndex_bar (f : Regular W) :
    invertIndex W (bar cs f) = bar cs (invertIndex W f) := by
  refine regular_induction cs
    (fun v => invertIndex W (bar cs v) = bar cs (invertIndex W v))
    ?_ ?_ ?_ ?_ ?_ f
  · simp only [bar_zero, map_zero]
  · simp only [bar_one, invertIndex_standard, inv_one]
  · intro f g hf hg
    simp only [bar_add, map_add, hf, hg]
  · intro c f hf
    simp only [bar_smul, map_smul, hf]
  · intro i f hf
    exact invertIndex_bar_left cs i f hf

end BMSZ.Counting.Hecke

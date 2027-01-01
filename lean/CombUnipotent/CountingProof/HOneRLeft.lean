import CombUnipotent.CountingProof.HeckeAction
import CombUnipotent.CountingProof.HOneRColumn
import CombUnipotent.CountingProof.HOneRBasis

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Index inversion interchanges the left and right simple operators. -/
theorem invertIndex_left (i : B) (v : Regular W) :
    invertIndex W (actLeft cs i v) = actRight cs i (invertIndex W v) := by
  refine Finsupp.induction_linear v ?_ ?_ ?_
  · simp only [map_zero]
  · intro v w hv hw
    simp only [map_add, hv, hw]
  · intro w c
    have hsingle : (Finsupp.single w c : Regular W) = c • standard w := by
      simp [standard, OAI.KLInvariance.Hecke.basis, Finsupp.smul_single]
    rw [hsingle]
    simp only [map_smul]
    rw [invertIndex_column cs i w, invertIndex_standard w]

end BMSZ.Counting.Hecke

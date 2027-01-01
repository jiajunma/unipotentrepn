import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HOneBarAdd
import CombUnipotent.CountingProof.HOneBarZero

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Bar commutes with a finite sum. -/
theorem bar_finite {ι : Type*} (S : Finset ι) (f : ι → Regular W) : bar cs (∑ i ∈ S, f i) = ∑ i ∈ S, bar cs (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, bar_zero cs]
  | insert a S ha ih =>
      simp only [Finset.sum_insert ha, bar_add cs, ih]

end BMSZ.Counting.Hecke

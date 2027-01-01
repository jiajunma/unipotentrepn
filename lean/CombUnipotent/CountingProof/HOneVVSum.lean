import CombUnipotent.CountingProof.HeckeColumn

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Evaluate a finite sum of vectors. -/
theorem regular_sum_entry {ι : Type*} (S : Finset ι) (f : ι → Regular W) (z : W) : (∑ i ∈ S, f i) z = ∑ i ∈ S, f i z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Finsupp.zero_apply]
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha, Finsupp.add_apply, ih]

end BMSZ.Counting.Hecke

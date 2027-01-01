import CombUnipotent.CountingProof.HeckeColumn

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Evaluate a Laurent coefficient of a vector sum. -/
theorem regular_sum_coeff {ι : Type*} (S : Finset ι) (f : ι → Regular W) (z : W) (n : ℤ) :
    ((∑ i ∈ S, f i) z).coeff n = ∑ i ∈ S, (f i z).coeff n := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, Finsupp.zero_apply, AddMonoidAlgebra.coeff_zero]
  | insert a S ha ih =>
      simp only [Finset.sum_insert ha, Finsupp.add_apply,
        AddMonoidAlgebra.coeff_add, ih]

end BMSZ.Counting.Hecke

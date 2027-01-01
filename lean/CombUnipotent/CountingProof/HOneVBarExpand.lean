import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HOneVExpand
import CombUnipotent.CountingProof.HOneVBSum
import CombUnipotent.CountingProof.HOneBarScale

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Bar expansion on the finite support. -/
theorem bar_expand (cs : CoxeterSystem M W) (f : Regular W) :
    bar cs f = ∑ x ∈ f.support, LaurentPolynomial.invert (f x) • bar cs (standard x) := by
  calc
    bar cs f = bar cs (∑ x ∈ f.support, f x • standard x) :=
      congrArg (bar cs) (regular_expand f)
    _ = ∑ x ∈ f.support, bar cs (f x • standard x) := bar_finite cs _ _
    _ = ∑ x ∈ f.support, LaurentPolynomial.invert (f x) • bar cs (standard x) :=
      Finset.sum_congr rfl (fun x _ => bar_smul cs (f x) (standard x))

end BMSZ.Counting.Hecke

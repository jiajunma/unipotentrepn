import CombUnipotent.CountingProof.HeckeCells

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Formula (I) over the complex numbers. -/
theorem complexDual_apply (b i x : W) :
    complexDual cs b i x =
      complexSign cs i * complexSign cs x * complexColumn cs (b * i) (b * x) := by
  unfold complexDual dualColumn complexSign complexColumn
  push_cast
  rw [pow_add]

end BMSZ.Counting.Hecke

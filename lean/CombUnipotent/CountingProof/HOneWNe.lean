import CombUnipotent.CountingProof.HeckeCells

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Nonvanishing of the complex sign. -/
theorem complexSign_ne (x : W) : complexSign cs x ≠ 0 := by
  unfold complexSign
  apply pow_ne_zero
  norm_num

end BMSZ.Counting.Hecke

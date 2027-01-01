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

/-- Bar commutes with integer multiples. -/
theorem bar_zsmul (n : ℤ) (f : Regular W) : bar cs (n • f) = n • bar cs f := by
  let h : Regular W →+ Regular W :=
    { toFun := bar cs
      map_zero' := bar_zero cs
      map_add' := bar_add cs }
  exact map_zsmul h n f

end BMSZ.Counting.Hecke

import CombUnipotent.CountingProof.HeckeCellBasis
import CombUnipotent.CountingProof.HOneWNe

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Signs from a matrix entry are nonzero. -/
theorem entry_sign_ne (p : W × W) (i j : W) :
    complexSign cs i * complexSign cs j * complexSign cs p.1 * complexSign cs p.2 ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (complexSign_ne cs i) (complexSign_ne cs j)) (complexSign_ne cs p.1)) (complexSign_ne cs p.2)

end BMSZ.Counting.Hecke

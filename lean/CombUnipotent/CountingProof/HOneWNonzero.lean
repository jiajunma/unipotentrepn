import CombUnipotent.CountingProof.HeckeCellBasis
import CombUnipotent.CountingProof.HOneWTwist
import CombUnipotent.CountingProof.HOneWTranspose
import CombUnipotent.CountingProof.HOneWFactor

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Entry reversal with the exact witnessing element. -/
theorem simple_entry_ne [Fintype W] {b : W} (hb : cs.IsLongest b) (p : W × W) (i j : W) :
    regularEntry (simpleBasis cs hb) p i j ≠ 0 ↔
      regularEntry (simpleBasis cs hb) (changeLeft b p)⁻¹ (b * j) (b * i) ≠ 0 := by
  rw [simple_entry_twist cs hb p i j,
    simple_entry_transpose cs hb (changeLeft b p)⁻¹ (b * j) (b * i), inv_inv]
  constructor
  · intro h hc
    apply h
    rw [hc, mul_zero]
  · intro h
    exact mul_ne_zero (entry_sign_ne cs p i j) h

end BMSZ.Counting.Hecke

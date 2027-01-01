import CombUnipotent.CountingProof.HeckeCellCharacter
import CombUnipotent.CountingProof.HOneQDouble

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The diagonal formula on a double cell. -/
theorem rightDiagonal_eq [Fintype W] (d : Basis W ℂ (W → ℂ)) (o g i : W) :
    rightDiagonal d o g i =
      if i ∈ Wall.double (Wall.lhs (doubleAction W)) (Wall.rhs (doubleAction W)) d o then
        regularEntry d (1, g) i i
      else 0 := by
  unfold rightDiagonal componentDiagonal
  rw [component_eq_double d o i] <;> rfl

end BMSZ.Counting.Hecke

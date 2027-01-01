import CombUnipotent.CountingProof.HOneFHom
import CombUnipotent.Continuation.RegularDiagonal

/-!
# Right types of double cells in H11

The comparison is by occurrence on the two actual quotients and paths of
the product action. In particular the order has no sign compatibility field.
-/

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Length parity as a character on the full reflection group. -/
def lengthCharacter : W →* ℂ := Classical.choose (sign_hom_exists cs)

variable [Fintype W] {V U : Type}
variable [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]

/-- Dimension of the space of right intertwiners into one component. -/
def cellMultiplicity (d : Basis W ℂ (W → ℂ)) (o : W) (X : Representation ℂ W V) : ℕ :=
  finrank ℂ (X.IntertwiningMap (rightCell d o))

/-- Occurrences in the order of the arrows on the two-sided components. -/
def ConstituentOrder (d : Basis W ℂ (W → ℂ)) (X : Representation ℂ W V)
    (Y : Representation ℂ W U) : Prop :=
  ∃ i j : W, cellMultiplicity d i X ≠ 0 ∧ cellMultiplicity d j Y ≠ 0 ∧
    Wall.both (Wall.lhs (doubleAction W)) (Wall.rhs (doubleAction W)) d i j

end BMSZ.Counting.Hecke

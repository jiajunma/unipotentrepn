import CombUnipotent.Annihilator.DoubleDegree
import CombUnipotent.JInduction.Passage
import Mathlib.LinearAlgebra.Dual.Lemmas
import CombUnipotent.JInduction.JRightQuotAmbient
import CombUnipotent.JInduction.JRightQuotModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}
  {X : Type} [AddCommGroup X] [Module ℂ X]

/-- Lift a nonzero quotient intertwiner into the actual principal coherent span at any integral subgroup. -/
theorem verma_right_quotient_lift (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] (u : R.weyl) (A0 : Representation ℂ (R.integralGroup lam) X) (i : Representation.IntertwiningMap A0 (Z.cellRightQuotient P c lam u)) (hi : i ≠ 0) : ∃ j : Representation.IntertwiningMap A0 (rightAction P c lam), j ≠ 0 ∧ ∀ x, j x ∈ Z.doubleSpan P c lam u := by
  have := R.root_geometry.finite
  unfold cellRightQuotient cellRightFactor at i
  exact cell_quotient_ambient (G := R.integralGroup lam)
    (X := ↥(Coh (P.system c.χ lam))) (Z := X)
    (A := rightAction P c lam) (V := Z.cellRightSpan P c lam u)
    (N := Z.cellRightStrict P c lam u) (C := A0) i hi

end BMSZ.Counting.Continuation.AV.Standards

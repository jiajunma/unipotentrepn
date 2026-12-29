import CombUnipotent.Annihilator.SimpleSigns
import CombUnipotent.Annihilator.JantzenEvaluation
import CombUnipotent.Annihilator.ComparisonMatrix

/-! # The right action of an integral reflection on normalized standards
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Standards
open Module Wall RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
    {T : Tensors Q} {I : Type} {Y : HighestLabels B I}
    (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight)

attribute [local instance] Flag.Roots.centre_input Standards.highest_input

theorem right_reflection (a : R.positive) (s : R.integralGroup lam)
    (hs : s.val = R.reflection a) (w : R.weyl) :
    rightAction P c lam s ((Z.basis P c lam).b w) =
      (Z.basis P c lam).b (w * R.reflection a) := by
  have h : rightAction P c lam s ((Z.basis P c lam).b w) =
      (Z.basis P c lam).b (w * s.val⁻¹) :=
    (Z.basis P c lam).right (P.invariant c lam R.centre_input.centre.2 T.invariantCharacters)
      (Q.integralIn lam s) w
  rw [h,hs]
  rfl

end BMSZ.Counting.Continuation.AV.Standards

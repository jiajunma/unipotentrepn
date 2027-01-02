import CombUnipotent.Annihilator.DoubleDegree
import CombUnipotent.JInduction.Passage
import Mathlib.LinearAlgebra.Dual.Lemmas
import CombUnipotent.JInduction.JRightQuotLe
import CombUnipotent.JInduction.JRightQuotModel
import CombUnipotent.JInduction.JBasalModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}
  {X : Type} [AddCommGroup X] [Module ℂ X]

/-- The subspace divided out has exactly the given ambient strict image. -/
theorem verma_right_quotient_image
    (Z : Standards R Y) (P : Products T Y.obj) (c : Central R)
    (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z]
    (u : R.weyl) :
    Submodule.map (Z.cellRightSpan P c lam u).toSubmodule.subtype
      (Z.cellRightStrict P c lam u).toSubmodule =
      Z.strictSpan P c lam u := by
  apply le_antisymm
  · rintro x ⟨y, hy, rfl⟩
    exact hy
  · intro x hx
    let y : (Z.cellRightSpan P c lam u).toSubmodule :=
      ⟨x, verma_right_quotient_le Z P c lam u hx⟩
    exact ⟨y, hx, rfl⟩

end BMSZ.Counting.Continuation.AV.Standards

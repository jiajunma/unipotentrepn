import CombUnipotent.JInduction.Passage
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.RepresentationTheory.Intertwining
import CombUnipotent.Annihilator.DoubleDegree
import CombUnipotent.JInduction.First
import CombUnipotent.JInduction.JActionRight
import CombUnipotent.JInduction.JRightQuotModel
import CombUnipotent.JInduction.JBasalModel
import CombUnipotent.JInduction.JVermaModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}
  {X : Type} [AddCommGroup X] [Module ℂ X]

/-- The actual Verma operators on the principal span transform by inverse multiplication. -/
theorem verma_right_row_product (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] [AV.VermaNumbers Z] (u : R.weyl) (U : Representation ℂ R.weyl X) (g : R.integralGroup lam) (y : (Z.cellRightSpan P c lam u).toSubmodule) (x : X) :
  U.asAlgebraHom (vermaElement Z P c lam (rightAction P c lam g y.val)) x =
    U.asAlgebraHom (vermaElement Z P c lam y.val) (U g.val⁻¹ x) := by
  rw [verma_element_right Z P c lam g y.val, map_mul,
    Representation.asAlgebraHom_single_one] <;> rfl

end BMSZ.Counting.Continuation.AV.Standards

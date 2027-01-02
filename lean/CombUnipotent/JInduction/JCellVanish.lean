import CombUnipotent.Annihilator.DoubleDegree
import Mathlib.Logic.Relation
import CombUnipotent.JInduction.JVermaHomogeneous
import CombUnipotent.JInduction.JVermaModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- An irreducible coefficient acts as zero below its first order. -/
theorem verma_label_vanish (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] [AV.VermaNumbers Z] (j : R.weyl) (d : ℕ) (hj : d < Z.order P c lam j) : (R.symmetric d).asAlgebraHom (vermaElement Z P c lam ((Z.irreducible P c lam) j)) = 0 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [verma_action_homogeneous Z P c lam (Z.irreducible P c lam j) d x]
  exact Z.matrix_vanish P c lam j hj x.val x.property

end BMSZ.Counting.Continuation.AV.Standards

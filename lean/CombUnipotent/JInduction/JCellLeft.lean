import CombUnipotent.Annihilator.DoubleDegree
import Mathlib.Logic.Relation
import CombUnipotent.JInduction.JBasalActions
import CombUnipotent.JInduction.JVermaModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- Left multiplication on the principal algebra span is unrestricted. -/
theorem verma_principal_left_mul (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] (u : R.weyl) : ∀ a b : MonoidAlgebra ℂ R.weyl, b ∈ Submodule.map (vermaElement Z P c lam) (Z.doubleSpan P c lam u) → a * b ∈ Submodule.map (vermaElement Z P c lam) (Z.doubleSpan P c lam u) := by
  intro a b hb
  exact ((verma_cell_actions Z P c lam u).1 b hb).1 a

end BMSZ.Counting.Continuation.AV.Standards

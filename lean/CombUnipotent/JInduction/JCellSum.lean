import CombUnipotent.Annihilator.DoubleDegree
import Mathlib.Logic.Relation
import CombUnipotent.JInduction.JCellRange
import CombUnipotent.JInduction.JBasalStrict
import CombUnipotent.JInduction.JBasalSplit
import CombUnipotent.JInduction.JVermaModel
import CombUnipotent.JInduction.JBasalModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- The principal image is the required sum of a subtype range and the strict image. -/
theorem verma_cell_sum (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] (u : R.weyl) : Submodule.map (vermaElement Z P c lam) (Z.doubleSpan P c lam u) = Submodule.span ℂ (Set.range (fun j : ↥(Z.doubleCell P c lam u) => vermaElement Z P c lam ((Z.irreducible P c lam) j.val))) ⊔ Submodule.map (vermaElement Z P c lam) (Z.strictSpan P c lam u) := by
  rw [verma_cell_range Z P c lam u, verma_cell_strict Z P c lam u]
  exact (verma_cell_split Z P c lam u).1

end BMSZ.Counting.Continuation.AV.Standards

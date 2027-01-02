import CombUnipotent.Annihilator.DoubleDegree
import CombUnipotent.JInduction.First
import Mathlib.Logic.Relation
import CombUnipotent.JInduction.JCellSum
import CombUnipotent.JInduction.JCellSelf
import CombUnipotent.JInduction.JVermaModel
import CombUnipotent.JInduction.JRankModel
import CombUnipotent.JInduction.JBasalModel

local notation "le_sup_left" => Submodule.mem_sup_left

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}
  {X : Type} [AddCommGroup X] [Module ℂ X]

/-- The coefficient at the chosen label belongs to the principal image. -/
theorem verma_principal_mem (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] (u : R.weyl) :
  vermaElement Z P c lam ((Z.irreducible P c lam) u) ∈ Submodule.map (vermaElement Z P c lam) (Z.doubleSpan P c lam u) := by
  rw [verma_cell_sum Z P c lam u]
  apply le_sup_left
  exact Submodule.subset_span ⟨⟨u, verma_cell_self Z P c lam u⟩, rfl⟩

end BMSZ.Counting.Continuation.AV.Standards

import CombUnipotent.Annihilator.DoubleDegree
import CombUnipotent.JInduction.First
import Mathlib.Logic.Relation
import CombUnipotent.JInduction.JCellSum
import CombUnipotent.JInduction.JCellVanish
import CombUnipotent.JInduction.JCellKernel
import CombUnipotent.JInduction.JVermaModel
import CombUnipotent.JInduction.JRankModel
import CombUnipotent.JInduction.JBasalModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}
  {X : Type} [AddCommGroup X] [Module ℂ X]

/-- The entire principal image lies in the homogeneous action kernel below the order. -/
theorem verma_principal_lower_kernel (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] [AV.VermaNumbers Z] (u : R.weyl) (hb : ∀ j ∈ Z.doubleCell P c lam u, (Z.order P c lam u) ≤ Z.order P c lam j) (hg : ∀ j ∈ Z.strictCell P c lam u, (Z.order P c lam u) < Z.order P c lam j) (e : ℕ) (he : e < (Z.order P c lam u)) : Submodule.map (vermaElement Z P c lam) (Z.doubleSpan P c lam u) ≤ LinearMap.ker ((R.symmetric e).asAlgebraHom).toLinearMap := by
  rw [verma_cell_sum Z P c lam u]
  refine sup_le ?_ ?_
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    apply LinearMap.mem_ker.mpr
    exact verma_label_vanish Z P c lam j.val e (he.trans_le (hb j.val j.property))
  · exact verma_strict_kernel Z P c lam u e (fun j hj => he.trans (hg j hj))

end BMSZ.Counting.Continuation.AV.Standards

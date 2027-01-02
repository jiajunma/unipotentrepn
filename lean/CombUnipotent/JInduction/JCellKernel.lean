import CombUnipotent.Annihilator.DoubleDegree
import Mathlib.Logic.Relation
import CombUnipotent.JInduction.JBasalStrict
import CombUnipotent.JInduction.JCellVanish
import CombUnipotent.JInduction.JVermaModel
import CombUnipotent.JInduction.JBasalModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- The entire strict image is contained in the homogeneous action kernel. -/
theorem verma_strict_kernel (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] [AV.VermaNumbers Z] (u : R.weyl) (d : ℕ) (hg : ∀ j ∈ Z.strictCell P c lam u, d < Z.order P c lam j) :
    Submodule.map (vermaElement Z P c lam) (Z.strictSpan P c lam u) ≤ LinearMap.ker ((R.symmetric d).asAlgebraHom).toLinearMap := by
  rw [verma_cell_strict Z P c lam u]
  apply Submodule.span_le.mpr
  rintro x ⟨j, hj, rfl⟩
  exact LinearMap.mem_ker.mpr (verma_label_vanish Z P c lam j d (hg j hj))

end BMSZ.Counting.Continuation.AV.Standards

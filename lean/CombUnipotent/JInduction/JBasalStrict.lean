import Mathlib.Algebra.MonoidAlgebra.Module
import CombUnipotent.JInduction.JBasalSpan
import CombUnipotent.JInduction.JBasalModel
import CombUnipotent.JInduction.JVermaModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Flag.Roots Relation
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- The actual strict image is the span on the strictly lower labels. -/
theorem verma_cell_strict (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] (u : R.weyl) :
    Submodule.map (vermaElement Z P c lam) (Z.strictSpan P c lam u) = Submodule.span ℂ ((fun v => vermaElement Z P c lam ((Z.irreducible P c lam) v)) '' (Z.strictCell P c lam u)) := by
  unfold strictSpan
  exact verma_cell_span Z P c lam (Z.strictCell P c lam u)

end BMSZ.Counting.Continuation.AV.Standards

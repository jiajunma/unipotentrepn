import Mathlib.Algebra.MonoidAlgebra.Module
import CombUnipotent.JInduction.JBasalModel
import CombUnipotent.JInduction.JVermaModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Flag.Roots Relation
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- The algebra image of a basal subspace is the span on its labels. -/
theorem verma_cell_span (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] (S : Set R.weyl) : Submodule.map (vermaElement Z P c lam) (basal (V := Coh (P.system c.χ lam)) (Z.irreducible P c lam) S) = Submodule.span ℂ ((fun v => vermaElement Z P c lam ((Z.irreducible P c lam) v)) '' (S)) := by
  unfold basal
  rw [Submodule.map_span, Set.image_image]

end BMSZ.Counting.Continuation.AV.Standards

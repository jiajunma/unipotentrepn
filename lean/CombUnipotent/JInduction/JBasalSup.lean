import Mathlib.Algebra.MonoidAlgebra.Module
import CombUnipotent.JInduction.JBasalLabels
import CombUnipotent.JInduction.JBasalModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Flag.Roots Relation
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- The principal coherent span is the sum of the two basal spaces. -/
theorem verma_cell_sup (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] (u : R.weyl) : Z.doubleSpan P c lam u = basal (V := Coh (P.system c.χ lam)) (Z.irreducible P c lam) (Z.doubleCell P c lam u) ⊔ Z.strictSpan P c lam u := by
  unfold doubleSpan strictSpan basal
  rw [verma_cell_labels Z P c lam u, Set.image_union, Submodule.span_union]

end BMSZ.Counting.Continuation.AV.Standards

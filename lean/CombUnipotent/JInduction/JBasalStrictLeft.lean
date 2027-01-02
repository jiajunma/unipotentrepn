import Mathlib.Algebra.MonoidAlgebra.Module
import CombUnipotent.JInduction.JBasalClosed
import CombUnipotent.JInduction.JBasalModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Flag.Roots Relation
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- The strict subspace is stable under the full left Weyl action. -/
theorem verma_cell_strict_left (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] (u : R.weyl) : Preserves (E := Coh (P.system c.χ lam)) ((Z.basis P c lam).action) (Z.strictSpan P c lam u) := by
  intro g
  unfold strictSpan
  apply basis_stable (V := Coh (P.system c.χ lam))
    (b := Z.irreducible P c lam) (S := Z.strictCell P c lam u)
  intro v hv w hw
  exact verma_cell_closed Z P c lam u v hv w
    (ReflTransGen.single (Or.inl ⟨g, hw⟩))

end BMSZ.Counting.Continuation.AV.Standards

import Mathlib.Algebra.MonoidAlgebra.Module
import CombUnipotent.JInduction.JBasalModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Flag.Roots Relation
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- The actual cell and its strict part have no common label. -/
theorem verma_cell_separate (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] (u : R.weyl) (v : R.weyl) (hv : v ∈ Z.doubleCell P c lam u) : v ∉ Z.strictCell P c lam u := by
  intro h
  exact h.2 hv.2

end BMSZ.Counting.Continuation.AV.Standards

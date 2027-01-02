import Mathlib.Algebra.MonoidAlgebra.Module
import CombUnipotent.JInduction.JBasalModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Flag.Roots Relation
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- A path out of a strictly reachable label stays strictly below. -/
theorem verma_cell_closed (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] (u : R.weyl) (v : R.weyl) (hv : v ∈ Z.strictCell P c lam u) (w : R.weyl) (h : Z.below P c lam v w) :
    w ∈ Z.strictCell P c lam u := by
  refine ⟨Relation.ReflTransGen.trans hv.1 h, ?_⟩
  intro hw
  exact hv.2 (Relation.ReflTransGen.trans h hw)

end BMSZ.Counting.Continuation.AV.Standards

import CombUnipotent.Annihilator.DoubleDegree
import Mathlib.Logic.Relation
import CombUnipotent.JInduction.JCellKernel
import CombUnipotent.JInduction.JVermaModel
import CombUnipotent.JInduction.JBasalModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- The strict image acts by zero under the order condition. -/
theorem verma_strict_vanish (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] [AV.VermaNumbers Z] (u : R.weyl) (d : ℕ) (hg : ∀ j ∈ Z.strictCell P c lam u, d < Z.order P c lam j) : ∀ a ∈ Submodule.map (vermaElement Z P c lam) (Z.strictSpan P c lam u), (R.symmetric d).asAlgebraHom a = 0 := by
  intro a ha
  exact LinearMap.mem_ker.mp (verma_strict_kernel Z P c lam u d hg ha)

end BMSZ.Counting.Continuation.AV.Standards

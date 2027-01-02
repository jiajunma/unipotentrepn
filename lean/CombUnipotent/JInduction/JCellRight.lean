import CombUnipotent.Annihilator.DoubleDegree
import Mathlib.Logic.Relation
import CombUnipotent.JInduction.JBasalIdeals
import CombUnipotent.JInduction.JVermaModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- Right multiplication on the principal span is unrestricted in the integral case. -/
theorem verma_principal_right_mul (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] (u : R.weyl) (hG : R.integralGroup lam = ⊤) : ∀ a b : MonoidAlgebra ℂ R.weyl, a ∈ Submodule.map (vermaElement Z P c lam) (Z.doubleSpan P c lam u) → a * b ∈ Submodule.map (vermaElement Z P c lam) (Z.doubleSpan P c lam u) := by
  intro a b ha
  exact ((verma_cell_ideals Z P c lam hG u).1 a ha).2 b

end BMSZ.Counting.Continuation.AV.Standards

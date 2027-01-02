import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Subrepresentation
import CombUnipotent.JInduction.First
import CombUnipotent.JInduction.Passage
import CombUnipotent.JInduction.GeneratedModel
import CombUnipotent.Annihilator.Inverse
import CombUnipotent.Annihilator.DoubleDegree
import CombUnipotent.Annihilator.CartanPolynomial
import CombUnipotent.JInduction.JActionRightBasis

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- The simple coordinate of a right translate is an inverse and direct coefficient sum. -/
theorem verma_integral_right_coordinates (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] [AV.VermaNumbers Z] [Fintype R.weyl] (j k : R.weyl) (h : R.integralGroup lam) :
  (Z.irreducible P c lam).coord k ((rightAction P c lam) h ((Z.irreducible P c lam) j)) = ∑ x : R.weyl, (Z.jantzen P c lam j x : ℂ) • (Z.irreducible P c lam).coord k ((Z.basis P c lam).b (x * h.val⁻¹)) := by
  rw [Z.expansion P c lam j]
  simp only [map_sum, map_smul, verma_action_right_basis Z P c lam h]

end BMSZ.Counting.Continuation.AV.Standards

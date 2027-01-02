import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Subrepresentation
import CombUnipotent.JInduction.First
import CombUnipotent.JInduction.Passage
import CombUnipotent.JInduction.GeneratedModel
import CombUnipotent.Annihilator.Inverse
import CombUnipotent.Annihilator.DoubleDegree
import CombUnipotent.Annihilator.CartanPolynomial
import CombUnipotent.JInduction.JVermaSingleton
import CombUnipotent.JInduction.JVermaModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- The actual Verma element is the sum of inverse coefficients against singletons. -/
theorem verma_integral_expansion (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] [AV.VermaNumbers Z] (u : R.weyl) [Fintype R.weyl] : (vermaElement Z P c lam ((Z.irreducible P c lam) u)) = ∑ x : R.weyl, (Z.jantzen P c lam u x : ℂ) • MonoidAlgebra.single x (1 : ℂ) := by
  rw [Z.expansion P c lam u, map_sum]
  refine Finset.sum_congr rfl ?_
  intro x hx
  rw [map_smul, verma_element_basis Z P c lam x]

end BMSZ.Counting.Continuation.AV.Standards

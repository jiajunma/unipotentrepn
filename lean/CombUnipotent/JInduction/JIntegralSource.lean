import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Subrepresentation
import CombUnipotent.JInduction.First
import CombUnipotent.JInduction.Passage
import CombUnipotent.JInduction.GeneratedModel
import CombUnipotent.Annihilator.Inverse
import CombUnipotent.Annihilator.DoubleDegree
import CombUnipotent.Annihilator.CartanPolynomial
import CombUnipotent.JInduction.JRangePreimage
import CombUnipotent.JInduction.JIntegralExpansion
import CombUnipotent.JInduction.JVermaModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- One element of the actual integral group algebra computes the inverse translate in the ambient algebra. -/
theorem verma_integral_source (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] [AV.VermaNumbers Z] (u : R.weyl) : ∃ a : MonoidAlgebra ℂ (R.integralGroup lam), MonoidAlgebra.single u⁻¹ (1 : ℂ) * (vermaElement Z P c lam ((Z.irreducible P c lam) u)) = MonoidAlgebra.mapDomainAlgHom ℂ ℂ (R.integralGroup lam).subtype a := by
  obtain ⟨a, ha, -⟩ := verma_range_unique Z P c lam u
  exact ⟨a, ha.1⟩

end BMSZ.Counting.Continuation.AV.Standards

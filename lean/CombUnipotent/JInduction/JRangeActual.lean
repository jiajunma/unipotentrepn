import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.RepresentationTheory.Intertwining
import CombUnipotent.Annihilator.Inverse
import CombUnipotent.Annihilator.DoubleDegree
import CombUnipotent.Annihilator.CartanPolynomial
import CombUnipotent.JInduction.JRangeFinite
import CombUnipotent.JInduction.JIntegralExpansion
import CombUnipotent.JInduction.JVermaModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- Evaluation of the actual Verma element gives the integer inverse coefficient. -/
theorem verma_range_coefficient
    (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight)
    [A : AV.RootAndCentre R] [AV.HighestCharacters Z] [AV.VermaNumbers Z]
    (u : R.weyl) (y : R.weyl) :
    (vermaElement Z P c lam ((Z.irreducible P c lam) u)).coeff y =
      (Z.jantzen P c lam u y : ℂ) := by
  have := R.root_geometry.finite
  letI := Fintype.ofFinite ↥R.weyl
  rw [verma_integral_expansion Z P c lam u]
  exact integral_range_finite (fun t => (Z.jantzen P c lam u t : ℂ)) y

end BMSZ.Counting.Continuation.AV.Standards

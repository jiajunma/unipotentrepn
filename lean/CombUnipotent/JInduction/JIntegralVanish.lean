import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Subrepresentation
import CombUnipotent.JInduction.First
import CombUnipotent.JInduction.Passage
import CombUnipotent.JInduction.GeneratedModel
import CombUnipotent.Annihilator.Inverse
import CombUnipotent.Annihilator.DoubleDegree
import CombUnipotent.Annihilator.CartanPolynomial
import CombUnipotent.JInduction.JIntegralZero
import CombUnipotent.JInduction.JCellVanish
import CombUnipotent.JInduction.JVermaModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- The fixed translated element acts by zero on every lower symmetric degree after restriction. -/
theorem verma_integral_vanish (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] [AV.VermaNumbers Z] (u : R.weyl) (a : MonoidAlgebra ℂ (R.integralGroup lam)) (ha : MonoidAlgebra.single u⁻¹ (1 : ℂ) * (vermaElement Z P c lam ((Z.irreducible P c lam) u)) = MonoidAlgebra.mapDomainAlgHom ℂ ℂ (R.integralGroup lam).subtype a) (e : ℕ) (he : e < (Z.order P c lam u)) : Representation.asAlgebraHom ((R.symmetric e).comp (R.integralGroup lam).subtype) a = 0 := by
  exact integral_translate_zero (R.integralGroup lam).subtype (R.symmetric e) u
    (vermaElement Z P c lam ((Z.irreducible P c lam) u)) a ha
    (verma_label_vanish Z P c lam u e he)

end BMSZ.Counting.Continuation.AV.Standards

import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.RepresentationTheory.Intertwining
import CombUnipotent.Annihilator.Inverse
import CombUnipotent.Annihilator.DoubleDegree
import CombUnipotent.Annihilator.CartanPolynomial
import CombUnipotent.JInduction.JRangeUnique
import CombUnipotent.JInduction.JRangeFormula
import CombUnipotent.JInduction.JRangeActual
import CombUnipotent.JInduction.JVermaModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- One preimage with the prescribed Jantzen coordinates works simultaneously in all degrees. -/
theorem verma_range_unique (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] [AV.VermaNumbers Z] (u : R.weyl) : ∃! a : MonoidAlgebra ℂ (R.integralGroup lam), (MonoidAlgebra.single u⁻¹ (1 : ℂ) * (vermaElement Z P c lam ((Z.irreducible P c lam) u)) = MonoidAlgebra.mapDomainAlgHom ℂ ℂ (R.integralGroup lam).subtype a) ∧ (∀ h : R.integralGroup lam, a.coeff h = (Z.jantzen P c lam u (u*h.val) : ℂ)) := by
  have hx : ∀ y : R.weyl, u⁻¹ * y ∉ R.integralGroup lam →
      (vermaElement Z P c lam ((Z.irreducible P c lam) u)).coeff y = 0 := by
    intro y hy
    rw [verma_range_coefficient, Z.lemma_3_5 P c lam u y hy, Int.cast_zero]
  obtain ⟨a, ha, hu⟩ :=
    (integral_range_unique (R.integralGroup lam) u
      (vermaElement Z P c lam ((Z.irreducible P c lam) u))).2 hx
  refine ⟨a, ⟨ha, ?_⟩, ?_⟩
  · intro h
    exact (integral_range_formula (R.integralGroup lam) u
      (vermaElement Z P c lam ((Z.irreducible P c lam) u)) a ha h).trans
      (verma_range_coefficient Z P c lam u (u * h.val))
  · intro b hb
    exact hu b hb.1

end BMSZ.Counting.Continuation.AV.Standards

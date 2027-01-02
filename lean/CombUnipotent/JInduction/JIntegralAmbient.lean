import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Subrepresentation
import CombUnipotent.JInduction.First
import CombUnipotent.JInduction.Passage
import CombUnipotent.JInduction.GeneratedModel
import CombUnipotent.Annihilator.Inverse
import CombUnipotent.Annihilator.DoubleDegree
import CombUnipotent.Annihilator.CartanPolynomial
import CombUnipotent.JInduction.JIntegralSource
import CombUnipotent.JInduction.JIntegralRank
import CombUnipotent.JInduction.JIntegralInclusion
import CombUnipotent.JInduction.JRankModel
import CombUnipotent.JInduction.JVermaModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- The concrete embedding from the integral first column generates the ambient column on the full Cartan. -/
theorem verma_integral_generated (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] [AV.VermaNumbers Z] (u : R.weyl) (v : ↥(Powers.space (E := B.h) ⊤ (Z.order P c lam u))) (f : ↥(Powers.space (E := B.h) ⊤ (Z.order P c lam u)) →ₗ[ℂ] ℂ) (hv : v ≠ 0) (hf : f ≠ 0) (hc : ∀ x, (R.symmetric (Z.order P c lam u)).asAlgebraHom (vermaElement Z P c lam ((Z.irreducible P c lam) u)) x = f x • v) : ∃ i : Representation.IntertwiningMap (rankColumn ((R.symmetric (Z.order P c lam u)).comp (R.integralGroup lam).subtype) ((R.symmetric (Z.order P c lam u)) u⁻¹ v)).toRepresentation ((R.symmetric (Z.order P c lam u)).comp (R.integralGroup lam).subtype), (∀ x, i x = x.val) ∧ i ≠ 0 ∧ generated (R.integralGroup lam).subtype (rankColumn ((R.symmetric (Z.order P c lam u)).comp (R.integralGroup lam).subtype) ((R.symmetric (Z.order P c lam u)) u⁻¹ v)).toRepresentation (R.symmetric (Z.order P c lam u)) i = rankColumn (R.symmetric (Z.order P c lam u)) v := by
  obtain ⟨a, ha⟩ := verma_integral_source Z P c lam u
  have htr := integral_translate_rank (R.integralGroup lam).subtype
    (R.symmetric (Z.order P c lam u)) u
    (vermaElement Z P c lam ((Z.irreducible P c lam) u)) a ha v f hv hc
  exact integral_column_inclusion (R.integralGroup lam).subtype
    (R.symmetric (Z.order P c lam u)) u v htr.1

end BMSZ.Counting.Continuation.AV.Standards

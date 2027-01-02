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
import CombUnipotent.JInduction.JVermaModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- The translated rank operator has the same row at an arbitrary common degree. -/
theorem verma_integral_rank_label (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] [AV.VermaNumbers Z] (j : R.weyl) (d : ℕ) (v : ↥(Powers.space (E := B.h) ⊤ d)) (f : ↥(Powers.space (E := B.h) ⊤ d) →ₗ[ℂ] ℂ) (hv : v ≠ 0) (hc : ∀ x, (R.symmetric d).asAlgebraHom (vermaElement Z P c lam ((Z.irreducible P c lam) j)) x = f x • v) : ((R.symmetric d) j⁻¹ v) ≠ 0 ∧ ∃ a : MonoidAlgebra ℂ (R.integralGroup lam), ∀ x, Representation.asAlgebraHom ((R.symmetric d).comp (R.integralGroup lam).subtype) a x = f x • ((R.symmetric d) j⁻¹ v) := by
  obtain ⟨a, ha⟩ := verma_integral_source Z P c lam j
  obtain ⟨hne, hrank⟩ := integral_translate_rank
    (R.integralGroup lam).subtype (R.symmetric d) j
    (vermaElement Z P c lam ((Z.irreducible P c lam) j)) a ha v f hv hc
  exact ⟨hne, a, hrank⟩

end BMSZ.Counting.Continuation.AV.Standards

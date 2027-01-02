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
import CombUnipotent.JInduction.JRankSimpleOnce
import CombUnipotent.JInduction.JIntegralLower
import CombUnipotent.JInduction.JIntegralVanish
import CombUnipotent.JInduction.JRankModel
import CombUnipotent.JInduction.JVermaModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- The actual translated integral column is simple and first at the given degree with multiplicity one. -/
theorem verma_integral_restricted (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] [AV.VermaNumbers Z] (u : R.weyl) (v : ↥(Powers.space (E := B.h) ⊤ (Z.order P c lam u))) (f : ↥(Powers.space (E := B.h) ⊤ (Z.order P c lam u)) →ₗ[ℂ] ℂ) (hv : v ≠ 0) (hf : f ≠ 0) (hc : ∀ x, (R.symmetric (Z.order P c lam u)).asAlgebraHom (vermaElement Z P c lam ((Z.irreducible P c lam) u)) x = f x • v) : IsSimpleOrder (Subrepresentation (rankColumn ((R.symmetric (Z.order P c lam u)).comp (R.integralGroup lam).subtype) ((R.symmetric (Z.order P c lam u)) u⁻¹ v)).toRepresentation) ∧ First (fun e => finrank ℂ (Representation.IntertwiningMap (rankColumn ((R.symmetric (Z.order P c lam u)).comp (R.integralGroup lam).subtype) ((R.symmetric (Z.order P c lam u)) u⁻¹ v)).toRepresentation ((R.symmetric e).comp (R.integralGroup lam).subtype))) (Z.order P c lam u) := by
  have := R.root_geometry.finite
  have := Powers.finite (E := B.h) ⊤ (Z.order P c lam u)
  letI : Fintype R.weyl := Fintype.ofFinite _
  letI : Fintype ↥(R.integralGroup lam) := Fintype.ofFinite _
  obtain ⟨a, ha⟩ := verma_integral_source Z P c lam u
  obtain ⟨hw, hr⟩ := integral_translate_rank
    (R.integralGroup lam).subtype (R.symmetric (Z.order P c lam u)) u
    (vermaElement Z P c lam ((Z.irreducible P c lam) u)) a ha v f hv hc
  obtain ⟨hs, hd⟩ := rank_column_simple_once
    ((R.symmetric (Z.order P c lam u)).comp (R.integralGroup lam).subtype)
    ((R.symmetric (Z.order P c lam u)) u⁻¹ v) f hw hf a hr
  refine ⟨hs, ?_⟩
  intro e he
  rcases he.eq_or_lt with heq | hlt
  · subst e
    rw [if_pos rfl]
    exact hd
  · rw [if_neg (ne_of_lt hlt)]
    exact integral_rank_lower
      ((R.symmetric (Z.order P c lam u)).comp (R.integralGroup lam).subtype)
      ((R.symmetric (Z.order P c lam u)) u⁻¹ v) f hw hf a hr
      ((R.symmetric e).comp (R.integralGroup lam).subtype)
      (verma_integral_vanish Z P c lam u a ha e hlt)

end BMSZ.Counting.Continuation.AV.Standards

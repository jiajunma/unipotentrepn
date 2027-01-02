import CombUnipotent.Annihilator.DoubleDegree
import CombUnipotent.JInduction.First
import Mathlib.Logic.Relation
import CombUnipotent.JInduction.JOccLower
import CombUnipotent.JInduction.JRankSimpleOnce
import CombUnipotent.JInduction.JVermaModel
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- The rank-one column in the first power is simple and first occurs there with multiplicity one. -/
theorem verma_rank_first (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] [AV.VermaNumbers Z] (u : R.weyl) (v : ↥(Powers.space (E := B.h) ⊤ (Z.order P c lam u))) (f : ↥(Powers.space (E := B.h) ⊤ (Z.order P c lam u)) →ₗ[ℂ] ℂ) (hv : v ≠ 0) (hf : f ≠ 0) (hc : ∀ x, (R.symmetric (Z.order P c lam u)).asAlgebraHom (vermaElement Z P c lam ((Z.irreducible P c lam) u)) x = f x • v) : IsSimpleOrder (Subrepresentation (rankColumn (R.symmetric (Z.order P c lam u)) v).toRepresentation) ∧ First (fun e => finrank ℂ ((rankColumn (R.symmetric (Z.order P c lam u)) v).toRepresentation.IntertwiningMap (R.symmetric e))) (Z.order P c lam u) := by
  have := R.root_geometry.finite
  have := Powers.finite (E := B.h) ⊤ (Z.order P c lam u)
  obtain ⟨hs, hfin⟩ := rank_column_simple_once
    (R.symmetric (Z.order P c lam u)) v f hv hf
    (vermaElement Z P c lam ((Z.irreducible P c lam) u)) hc
  refine ⟨?_, ?_⟩
  · exact hs
  · intro e he
    dsimp only
    rcases he.eq_or_lt with rfl | hlt
    · rw [ite_eq_left rfl]
      exact hfin
    · rw [ite_eq_right (ne_of_lt hlt)]
      exact verma_rank_lower Z P c lam u (Z.order P c lam u) v f hv hf hc e hlt

end BMSZ.Counting.Continuation.AV.Standards

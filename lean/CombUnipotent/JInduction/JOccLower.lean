import CombUnipotent.Annihilator.DoubleDegree
import CombUnipotent.JInduction.First
import Mathlib.Logic.Relation
import CombUnipotent.JInduction.JOccMap
import CombUnipotent.JInduction.JCellVanish
import CombUnipotent.JInduction.JVermaModel
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- The generated column has no occurrence in any symmetric power of smaller degree. -/
theorem verma_rank_lower (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] [AV.VermaNumbers Z] (u : R.weyl) (d : ℕ) (v : ↥(Powers.space (E := B.h) ⊤ d)) (f : ↥(Powers.space (E := B.h) ⊤ d) →ₗ[ℂ] ℂ) (hv : v ≠ 0) (hf : f ≠ 0) (hc : ∀ x, (R.symmetric d).asAlgebraHom (vermaElement Z P c lam ((Z.irreducible P c lam) u)) x = f x • v) (e : ℕ) (he : e < (Z.order P c lam u)) :
    finrank ℂ ((rankColumn (R.symmetric d) v).toRepresentation.IntertwiningMap (R.symmetric e)) = 0 := by
  have := R.root_geometry.finite
  letI : Subsingleton ((rankColumn (R.symmetric d) v).toRepresentation.IntertwiningMap (R.symmetric e)) :=
    ⟨fun L M => by
      have hL := rank_column_map_zero (R.symmetric d) v f hv hf
        (vermaElement Z P c lam ((Z.irreducible P c lam) u)) hc
        (R.symmetric e) (verma_label_vanish Z P c lam u e he) L
      have hM := rank_column_map_zero (R.symmetric d) v f hv hf
        (vermaElement Z P c lam ((Z.irreducible P c lam) u)) hc
        (R.symmetric e) (verma_label_vanish Z P c lam u e he) M
      exact hL.trans hM.symm⟩
  exact Module.finrank_eq_zero_of_subsingleton ℂ _

end BMSZ.Counting.Continuation.AV.Standards

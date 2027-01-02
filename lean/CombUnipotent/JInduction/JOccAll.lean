import CombUnipotent.Annihilator.DoubleDegree
import CombUnipotent.JInduction.First
import Mathlib.Logic.Relation
import CombUnipotent.JInduction.JOccEqual
import CombUnipotent.JInduction.JOccFirst
import CombUnipotent.JInduction.JCellSelf
import CombUnipotent.JInduction.JVermaModel
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- Every displayed column is simple of the same first degree. -/
theorem verma_rank_all (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] [AV.VermaNumbers Z] (u : R.weyl) (v : R.weyl → ↥(Powers.space (E := B.h) ⊤ (Z.order P c lam u))) (f : R.weyl → ↥(Powers.space (E := B.h) ⊤ (Z.order P c lam u)) →ₗ[ℂ] ℂ) (hv : ∀ j ∈ Z.doubleCell P c lam u, v j ≠ 0) (hf : ∀ j ∈ Z.doubleCell P c lam u, f j ≠ 0) (hc : ∀ j ∈ Z.doubleCell P c lam u, ∀ x, (R.symmetric (Z.order P c lam u)).asAlgebraHom (vermaElement Z P c lam ((Z.irreducible P c lam) j)) x = f j x • v j) (hl : ∀ j ∈ Z.doubleCell P c lam u, ∀ k ∈ Z.doubleCell P c lam u, edge (V := Coh (P.system c.χ lam)) (Z.basis P c lam).action (Z.irreducible P c lam) j k → (∃ t : ℂ, f k = t • f j)) (hr : ∀ j ∈ Z.doubleCell P c lam u, ∀ k ∈ Z.doubleCell P c lam u, edge (V := Coh (P.system c.χ lam)) (rightAction P c lam) (Z.irreducible P c lam) j k → (∃ t : ℂ, v k = t • v j)) : ∀ j ∈ Z.doubleCell P c lam u, IsSimpleOrder (Subrepresentation (rankColumn (R.symmetric (Z.order P c lam u)) (v j)).toRepresentation) ∧ First (fun e => finrank ℂ ((rankColumn (R.symmetric (Z.order P c lam u)) (v j)).toRepresentation.IntertwiningMap (R.symmetric e))) (Z.order P c lam u) := by
  intro j hj
  have h := verma_rank_equal Z P c lam u (Z.order P c lam u) v f hv hf hc hl hr j hj
  rw [← h]
  have hu := verma_cell_self Z P c lam u
  exact verma_rank_first Z P c lam u (v u) (f u) (hv u hu) (hf u hu) (hc u hu)

end BMSZ.Counting.Continuation.AV.Standards

import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Subrepresentation
import CombUnipotent.JInduction.First
import CombUnipotent.JInduction.Passage
import CombUnipotent.JInduction.GeneratedModel
import CombUnipotent.Annihilator.Inverse
import CombUnipotent.Annihilator.DoubleDegree
import CombUnipotent.Annihilator.CartanPolynomial
import CombUnipotent.JInduction.JAcrossEqual
import CombUnipotent.JInduction.JOccEqual
import CombUnipotent.JInduction.JCellSelf
import CombUnipotent.JInduction.JIntegralComparison
import CombUnipotent.JInduction.JRankModel
import CombUnipotent.JInduction.JVermaModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- The actual integral and ambient columns are constant across the cell and their first copies agree by generation. -/
theorem verma_integral_cell_first (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] [AV.VermaNumbers Z] (u : R.weyl) (v : R.weyl → ↥(Powers.space (E := B.h) ⊤ (Z.order P c lam u))) (f : R.weyl → ↥(Powers.space (E := B.h) ⊤ (Z.order P c lam u)) →ₗ[ℂ] ℂ) (hv : ∀ j ∈ Z.doubleCell P c lam u, v j ≠ 0) (hf : ∀ j ∈ Z.doubleCell P c lam u, f j ≠ 0) (hc : ∀ j ∈ Z.doubleCell P c lam u, ∀ x, (R.symmetric (Z.order P c lam u)).asAlgebraHom (vermaElement Z P c lam ((Z.irreducible P c lam) j)) x = f j x • v j) (hl : ∀ j ∈ Z.doubleCell P c lam u, ∀ k ∈ Z.doubleCell P c lam u, edge (V := Coh (P.system c.χ lam)) (Z.basis P c lam).action (Z.irreducible P c lam) j k → (∃ t : ℂ, f k = t • f j)) (hr : ∀ j ∈ Z.doubleCell P c lam u, ∀ k ∈ Z.doubleCell P c lam u, edge (V := Coh (P.system c.χ lam)) (rightAction P c lam) (Z.irreducible P c lam) j k → (∃ t : ℂ, v k = t • v j)) : (∀ j ∈ (Z.doubleCell P c lam u), (rankColumn ((R.symmetric (Z.order P c lam u)).comp (R.integralGroup lam).subtype) ((R.symmetric (Z.order P c lam u)) u⁻¹ (v u))) = (rankColumn ((R.symmetric (Z.order P c lam u)).comp (R.integralGroup lam).subtype) ((R.symmetric (Z.order P c lam u)) j⁻¹ (v j)))) ∧ (∀ j ∈ Z.doubleCell P c lam u, (rankColumn (R.symmetric (Z.order P c lam u)) (v u)) = (rankColumn (R.symmetric (Z.order P c lam u)) (v j))) ∧ ((IsSimpleOrder (Subrepresentation (rankColumn ((R.symmetric (Z.order P c lam u)).comp (R.integralGroup lam).subtype) ((R.symmetric (Z.order P c lam u)) u⁻¹ (v u))).toRepresentation) ∧ First (fun e => finrank ℂ (Representation.IntertwiningMap (rankColumn ((R.symmetric (Z.order P c lam u)).comp (R.integralGroup lam).subtype) ((R.symmetric (Z.order P c lam u)) u⁻¹ (v u))).toRepresentation ((R.symmetric e).comp (R.integralGroup lam).subtype))) (Z.order P c lam u)) ∧ (IsSimpleOrder (Subrepresentation (rankColumn (R.symmetric (Z.order P c lam u)) (v u)).toRepresentation) ∧ First (fun e => finrank ℂ ((rankColumn (R.symmetric (Z.order P c lam u)) (v u)).toRepresentation.IntertwiningMap (R.symmetric e))) (Z.order P c lam u)) ∧ (∃ i : Representation.IntertwiningMap (rankColumn ((R.symmetric (Z.order P c lam u)).comp (R.integralGroup lam).subtype) ((R.symmetric (Z.order P c lam u)) u⁻¹ (v u))).toRepresentation ((R.symmetric (Z.order P c lam u)).comp (R.integralGroup lam).subtype), (∀ x, i x = x.val) ∧ i ≠ 0 ∧ generated (R.integralGroup lam).subtype (rankColumn ((R.symmetric (Z.order P c lam u)).comp (R.integralGroup lam).subtype) ((R.symmetric (Z.order P c lam u)) u⁻¹ (v u))).toRepresentation (R.symmetric (Z.order P c lam u)) i = rankColumn (R.symmetric (Z.order P c lam u)) (v u))) := by
  have hu := verma_cell_self Z P c lam u
  exact ⟨verma_integral_cell_equal Z P c lam u (Z.order P c lam u) v f hv hf hc hl hr,
    verma_rank_equal Z P c lam u (Z.order P c lam u) v f hv hf hc hl hr,
    verma_integral_comparison Z P c lam u (v u) (f u) (hv u hu) (hf u hu) (hc u hu)⟩

end BMSZ.Counting.Continuation.AV.Standards

import CombUnipotent.Annihilator.DoubleDegree
import CombUnipotent.JInduction.First
import Mathlib.Logic.Relation
import CombUnipotent.JInduction.JOccEqual
import CombUnipotent.JInduction.JOccAll
import CombUnipotent.JInduction.JCellSelf
import CombUnipotent.JInduction.JCellFirst
import CombUnipotent.JInduction.JVermaModel
import CombUnipotent.JInduction.JRankModel
import CombUnipotent.JInduction.JBasalModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- The supported block acts on the common simple column with its exact first degree. -/
theorem verma_cell_first_type (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] [AV.VermaNumbers Z] (u : R.weyl) (hG : R.integralGroup lam = ⊤) (hg : ∀ j ∈ Z.strictCell P c lam u, (Z.order P c lam u) < Z.order P c lam j) (v : R.weyl → ↥(Powers.space (E := B.h) ⊤ (Z.order P c lam u))) (f : R.weyl → ↥(Powers.space (E := B.h) ⊤ (Z.order P c lam u)) →ₗ[ℂ] ℂ) (hv : ∀ j ∈ Z.doubleCell P c lam u, v j ≠ 0) (hf : ∀ j ∈ Z.doubleCell P c lam u, f j ≠ 0) (hc : ∀ j ∈ Z.doubleCell P c lam u, ∀ x, (R.symmetric (Z.order P c lam u)).asAlgebraHom (vermaElement Z P c lam ((Z.irreducible P c lam) j)) x = f j x • v j) (hl : ∀ j ∈ Z.doubleCell P c lam u, ∀ k ∈ Z.doubleCell P c lam u, edge (V := Coh (P.system c.χ lam)) (Z.basis P c lam).action (Z.irreducible P c lam) j k → (∃ t : ℂ, f k = t • f j)) (hr : ∀ j ∈ Z.doubleCell P c lam u, ∀ k ∈ Z.doubleCell P c lam u, edge (V := Coh (P.system c.χ lam)) (rightAction P c lam) (Z.irreducible P c lam) j k → (∃ t : ℂ, v k = t • v j)) : (∀ j ∈ Z.doubleCell P c lam u, (rankColumn (R.symmetric (Z.order P c lam u)) (v u)) = (rankColumn (R.symmetric (Z.order P c lam u)) (v j))) ∧ (IsSimpleOrder (Subrepresentation (rankColumn (R.symmetric (Z.order P c lam u)) (v u)).toRepresentation) ∧ First (fun e => finrank ℂ ((rankColumn (R.symmetric (Z.order P c lam u)) (v u)).toRepresentation.IntertwiningMap (R.symmetric e))) (Z.order P c lam u)) ∧ (∃ i : (rankColumn (R.symmetric (Z.order P c lam u)) (v u)).toRepresentation.IntertwiningMap (R.symmetric (Z.order P c lam u)), (∀ z, i z = z.val) ∧ (∃ q : (R.symmetric (Z.order P c lam u)).IntertwiningMap (rankColumn (R.symmetric (Z.order P c lam u)) (v u)).toRepresentation, q.toLinearMap.comp i.toLinearMap = LinearMap.id ∧ Set.image (R.symmetric (Z.order P c lam u)).asAlgebraHom (Submodule.map (vermaElement Z P c lam) (Z.doubleSpan P c lam u) : Set (MonoidAlgebra ℂ R.weyl)) = Set.range (fun B : Module.End ℂ (rankColumn (R.symmetric (Z.order P c lam u)) (v u)).toSubmodule => i.toLinearMap.comp (B.comp q.toLinearMap)) ∧ (∀ a ∈ Submodule.map (vermaElement Z P c lam) (Z.doubleSpan P c lam u), (R.symmetric (Z.order P c lam u)).asAlgebraHom a = 0 ↔ (rankColumn (R.symmetric (Z.order P c lam u)) (v u)).toRepresentation.asAlgebraHom a = 0))) := by
  exact ⟨verma_rank_equal Z P c lam u (Z.order P c lam u) v f hv hf hc hl hr,
    verma_rank_all Z P c lam u v f hv hf hc hl hr u
      (verma_cell_self Z P c lam u),
    verma_first_block Z P c lam u hG hg v f hv hf hc hl hr⟩

end BMSZ.Counting.Continuation.AV.Standards

import CombUnipotent.Annihilator.DoubleDegree
import CombUnipotent.JInduction.First
import Mathlib.Logic.Relation
import CombUnipotent.JInduction.JOccType
import CombUnipotent.JInduction.JCellSelf
import CombUnipotent.JInduction.JSepActive
import CombUnipotent.JInduction.JSepExclude
import CombUnipotent.JInduction.JVermaModel
import CombUnipotent.JInduction.JRankModel
import CombUnipotent.JInduction.JBasalModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}
  {X : Type} [AddCommGroup X] [Module ℂ X]

/-- The leading column is supported and first with multiplicity one, and all other supported simple types occur later. -/
theorem verma_cell_degree_separation (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] [AV.VermaNumbers Z] (u : R.weyl) (hG : R.integralGroup lam = ⊤) (hg : ∀ j ∈ Z.strictCell P c lam u, (Z.order P c lam u) < Z.order P c lam j) (v : R.weyl → ↥(Powers.space (E := B.h) ⊤ (Z.order P c lam u))) (f : R.weyl → ↥(Powers.space (E := B.h) ⊤ (Z.order P c lam u)) →ₗ[ℂ] ℂ) (hv : ∀ j ∈ Z.doubleCell P c lam u, v j ≠ 0) (hf : ∀ j ∈ Z.doubleCell P c lam u, f j ≠ 0) (hc : ∀ j ∈ Z.doubleCell P c lam u, ∀ x, (R.symmetric (Z.order P c lam u)).asAlgebraHom (vermaElement Z P c lam ((Z.irreducible P c lam) j)) x = f j x • v j) (hl : ∀ j ∈ Z.doubleCell P c lam u, ∀ k ∈ Z.doubleCell P c lam u, edge (V := Coh (P.system c.χ lam)) (Z.basis P c lam).action (Z.irreducible P c lam) j k → (∃ t : ℂ, f k = t • f j)) (hr : ∀ j ∈ Z.doubleCell P c lam u, ∀ k ∈ Z.doubleCell P c lam u, edge (V := Coh (P.system c.χ lam)) (rightAction P c lam) (Z.irreducible P c lam) j k → (∃ t : ℂ, v k = t • v j)) (hb : ∀ j ∈ Z.doubleCell P c lam u, (Z.order P c lam u) ≤ Z.order P c lam j) : (IsSimpleOrder (Subrepresentation (rankColumn (R.symmetric (Z.order P c lam u)) (v u)).toRepresentation) ∧ First (fun e => finrank ℂ ((rankColumn (R.symmetric (Z.order P c lam u)) (v u)).toRepresentation.IntertwiningMap (R.symmetric e))) (Z.order P c lam u)) ∧ (∃ a ∈ Submodule.map (vermaElement Z P c lam) (Z.doubleSpan P c lam u), (rankColumn (R.symmetric (Z.order P c lam u)) (v u)).toRepresentation.asAlgebraHom a ≠ 0) ∧ (∀ (U : Representation ℂ R.weyl X) (hU : U.IsIrreducible) (hu : (∃ a ∈ Submodule.map (vermaElement Z P c lam) (Z.doubleSpan P c lam u), U.asAlgebraHom a ≠ 0)) (hn : ¬ Nonempty (Representation.Equiv U (rankColumn (R.symmetric (Z.order P c lam u)) (v u)).toRepresentation)) , ∀ e ≤ (Z.order P c lam u), finrank ℂ (U.IntertwiningMap (R.symmetric e)) = 0) := by
  have hfirst := (verma_cell_first_type Z P c lam u hG hg v f hv hf hc hl hr).2.1
  have hw := verma_cell_self Z P c lam u
  have hs := verma_column_supported Z P c lam u (Z.order P c lam u) (v u) (f u) (hv u hw) (hf u hw) (hc u hw)
  exact ⟨hfirst, hs, fun U hU hu hn => verma_cell_exclude Z P c lam u hG hg v f hv hf hc hl hr hb U hU hu hn⟩

end BMSZ.Counting.Continuation.AV.Standards

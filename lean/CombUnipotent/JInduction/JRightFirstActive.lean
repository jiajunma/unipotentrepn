import CombUnipotent.JInduction.Passage
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.RepresentationTheory.Intertwining
import CombUnipotent.Annihilator.DoubleDegree
import CombUnipotent.JInduction.First
import CombUnipotent.JInduction.JCellSelf
import CombUnipotent.JInduction.JSepMember
import CombUnipotent.JInduction.JColumnActive
import CombUnipotent.JInduction.JRightQuotModel
import CombUnipotent.JInduction.JBasalModel
import CombUnipotent.JInduction.JVermaModel
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}
  {X : Type} [AddCommGroup X] [Module ℂ X]

/-- The principal image has a nonzero operator on the leading column. -/
theorem verma_right_first_active (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] [AV.VermaNumbers Z] (u : R.weyl) (v : R.weyl → ↥(Powers.space (E := B.h) ⊤ (Z.order P c lam u))) (f : R.weyl → ↥(Powers.space (E := B.h) ⊤ (Z.order P c lam u)) →ₗ[ℂ] ℂ) (hv : ∀ j ∈ Z.doubleCell P c lam u, v j ≠ 0) (hf : ∀ j ∈ Z.doubleCell P c lam u, f j ≠ 0) (hc : ∀ j ∈ Z.doubleCell P c lam u, ∀ x, (R.symmetric (Z.order P c lam u)).asAlgebraHom (vermaElement Z P c lam ((Z.irreducible P c lam) j)) x = f j x • v j) : ∃ a ∈ Submodule.map (vermaElement Z P c lam) (Z.doubleSpan P c lam u), (rankColumn (R.symmetric (Z.order P c lam u)) (v u)).toRepresentation.asAlgebraHom a ≠ 0 := by
  have hw := verma_cell_self Z P c lam u
  refine ⟨vermaElement Z P c lam ((Z.irreducible P c lam) u),
    verma_principal_mem Z P c lam u, ?_⟩
  exact verma_simple_column_active Z P c lam u (Z.order P c lam u) (v u) (f u)
    (hv u hw) (hf u hw) (hc u hw)

end BMSZ.Counting.Continuation.AV.Standards

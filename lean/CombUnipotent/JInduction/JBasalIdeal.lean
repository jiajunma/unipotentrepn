import Mathlib.Algebra.MonoidAlgebra.Module
import CombUnipotent.JInduction.JBasalAlgebra
import CombUnipotent.JInduction.JBasalRightAlgebra
import CombUnipotent.JInduction.JBasalModel
import CombUnipotent.JInduction.JVermaModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Flag.Roots Relation
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- Both products are unrestricted for a full integral subgroup. -/
theorem verma_cell_ideal (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] (hG : R.integralGroup lam = ⊤) (U : Submodule ℂ (Coh (P.system c.χ lam))) (hL : Preserves (E := Coh (P.system c.χ lam)) ((Z.basis P c lam).action) U) (hR : Preserves (E := Coh (P.system c.χ lam)) (rightAction P c lam) U) : (∀ a ∈ Submodule.map (vermaElement Z P c lam) (U), (∀ b : MonoidAlgebra ℂ R.weyl, b * a ∈ Submodule.map (vermaElement Z P c lam) (U)) ∧ (∀ b : MonoidAlgebra ℂ R.weyl, a * b ∈ Submodule.map (vermaElement Z P c lam) (U))) := by
  intro a ha
  exact ⟨fun b => verma_cell_algebra Z P c lam U hL a ha b,
    fun b => verma_cell_right_algebra Z P c lam hG U hR a ha b⟩

end BMSZ.Counting.Continuation.AV.Standards

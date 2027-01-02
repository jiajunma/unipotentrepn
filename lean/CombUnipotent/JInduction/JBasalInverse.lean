import Mathlib.Algebra.MonoidAlgebra.Module
import CombUnipotent.JInduction.JActionRight
import CombUnipotent.JInduction.JBasalModel
import CombUnipotent.JInduction.JVermaModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Flag.Roots Relation
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- Each integral translate acts by the inverse singleton on the right. -/
theorem verma_cell_inverse (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] (U : Submodule ℂ (Coh (P.system c.χ lam))) (hR : Preserves (E := Coh (P.system c.χ lam)) (rightAction P c lam) U) (a : MonoidAlgebra ℂ R.weyl) (ha : a ∈ Submodule.map (vermaElement Z P c lam) (U)) (h : R.integralGroup lam) :
    a * MonoidAlgebra.single h.val⁻¹ (1 : ℂ) ∈ Submodule.map (vermaElement Z P c lam) (U) := by
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp ha
  exact Submodule.mem_map.mpr ⟨rightAction P c lam h x, hR h x hx,
    verma_element_right Z P c lam h x⟩

end BMSZ.Counting.Continuation.AV.Standards

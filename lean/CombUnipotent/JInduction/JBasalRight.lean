import Mathlib.Algebra.MonoidAlgebra.Module
import CombUnipotent.JInduction.JBasalInverse
import CombUnipotent.JInduction.JBasalModel
import CombUnipotent.JInduction.JVermaModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Flag.Roots Relation
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- Every integral singleton on the right preserves the image. -/
theorem verma_cell_right (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] (U : Submodule ℂ (Coh (P.system c.χ lam))) (hR : Preserves (E := Coh (P.system c.χ lam)) (rightAction P c lam) U) (a : MonoidAlgebra ℂ R.weyl) (ha : a ∈ Submodule.map (vermaElement Z P c lam) (U)) (h : R.integralGroup lam) : a * MonoidAlgebra.single h.val (1 : ℂ) ∈ Submodule.map (vermaElement Z P c lam) (U) := by
  have h' := verma_cell_inverse Z P c lam U hR a ha h⁻¹
  change a * MonoidAlgebra.single (h.val⁻¹)⁻¹ (1 : ℂ) ∈
    Submodule.map (vermaElement Z P c lam) U at h'
  rwa [inv_inv] at h'

end BMSZ.Counting.Continuation.AV.Standards

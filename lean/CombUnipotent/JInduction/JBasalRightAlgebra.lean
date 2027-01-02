import Mathlib.Algebra.MonoidAlgebra.Module
import CombUnipotent.JInduction.JBasalFull
import CombUnipotent.JInduction.JBasalModel
import CombUnipotent.JInduction.JVermaModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Flag.Roots Relation
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- A full integral subgroup supplies the right algebra action. -/
theorem verma_cell_right_algebra (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] (hG : R.integralGroup lam = ⊤) (U : Submodule ℂ (Coh (P.system c.χ lam))) (hR : Preserves (E := Coh (P.system c.χ lam)) (rightAction P c lam) U) (a : MonoidAlgebra ℂ R.weyl) (ha : a ∈ Submodule.map (vermaElement Z P c lam) (U)) (b : MonoidAlgebra ℂ R.weyl) : a * b ∈ Submodule.map (vermaElement Z P c lam) (U) := by
  apply MonoidAlgebra.induction_on
    (motive := fun t : MonoidAlgebra ℂ R.weyl =>
      a * t ∈ Submodule.map (vermaElement Z P c lam) U)
  · intro g
    exact verma_cell_full Z P c lam hG U hR a ha g
  · intro x y hx hy
    rw [mul_add]
    exact Submodule.add_mem _ hx hy
  · intro r x hx
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ r hx

end BMSZ.Counting.Continuation.AV.Standards

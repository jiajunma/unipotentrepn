import Mathlib.Algebra.MonoidAlgebra.Module
import CombUnipotent.JInduction.JBasalLeft
import CombUnipotent.JInduction.JBasalModel
import CombUnipotent.JInduction.JVermaModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Flag.Roots Relation
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- The entire group algebra acts from the left. -/
theorem verma_cell_algebra (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] (U : Submodule ℂ (Coh (P.system c.χ lam))) (hL : Preserves (E := Coh (P.system c.χ lam)) ((Z.basis P c lam).action) U) (a : MonoidAlgebra ℂ R.weyl) (ha : a ∈ Submodule.map (vermaElement Z P c lam) (U)) (b : MonoidAlgebra ℂ R.weyl) : b * a ∈ Submodule.map (vermaElement Z P c lam) (U) := by
  refine MonoidAlgebra.induction_on
    (motive := fun t : MonoidAlgebra ℂ R.weyl =>
      t * a ∈ Submodule.map (vermaElement Z P c lam) U) b ?_ ?_ ?_
  · intro g
    exact verma_cell_left Z P c lam U hL a ha g
  · intro x y hx hy
    rw [add_mul]
    exact Submodule.add_mem _ hx hy
  · intro s x hx
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ s hx

end BMSZ.Counting.Continuation.AV.Standards

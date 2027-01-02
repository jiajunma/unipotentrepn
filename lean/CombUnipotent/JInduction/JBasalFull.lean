import Mathlib.Algebra.MonoidAlgebra.Module
import CombUnipotent.JInduction.JBasalRight
import CombUnipotent.JInduction.JBasalModel
import CombUnipotent.JInduction.JVermaModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Flag.Roots Relation
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- When the integral subgroup is full every ambient singleton acts from the right. -/
theorem verma_cell_full (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] (hG : R.integralGroup lam = ⊤) (U : Submodule ℂ (Coh (P.system c.χ lam))) (hR : Preserves (E := Coh (P.system c.χ lam)) (rightAction P c lam) U) (a : MonoidAlgebra ℂ R.weyl) (ha : a ∈ Submodule.map (vermaElement Z P c lam) (U)) (g : R.weyl) : a * MonoidAlgebra.single g (1 : ℂ) ∈ Submodule.map (vermaElement Z P c lam) (U) := by
  have hg : g ∈ R.integralGroup lam := by
    rw [hG]
    simp
  exact verma_cell_right Z P c lam U hR a ha ⟨g, hg⟩

end BMSZ.Counting.Continuation.AV.Standards

import Mathlib.Algebra.MonoidAlgebra.Module
import CombUnipotent.JInduction.JActionLeft
import CombUnipotent.JInduction.JBasalModel
import CombUnipotent.JInduction.JVermaModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Flag.Roots Relation
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- Each ambient singleton preserves the image by left multiplication. -/
theorem verma_cell_left (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] (U : Submodule ℂ (Coh (P.system c.χ lam))) (hL : Preserves (E := Coh (P.system c.χ lam)) ((Z.basis P c lam).action) U) (a : MonoidAlgebra ℂ R.weyl) (ha : a ∈ Submodule.map (vermaElement Z P c lam) (U)) (g : R.weyl) : MonoidAlgebra.single g (1 : ℂ) * a ∈ Submodule.map (vermaElement Z P c lam) (U) := by
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp ha
  exact Submodule.mem_map.mpr
    ⟨(Z.basis P c lam).action g x, hL g x hx,
      verma_element_left Z P c lam g x⟩

end BMSZ.Counting.Continuation.AV.Standards

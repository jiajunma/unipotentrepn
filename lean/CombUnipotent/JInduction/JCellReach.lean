import CombUnipotent.Annihilator.DoubleDegree
import Mathlib.Logic.Relation
import CombUnipotent.JInduction.JCellPath

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- All labels in the double cell are reached by internal coefficient arrows. -/
theorem verma_cell_reach (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] (u : R.weyl) (hu : u ∈ Z.doubleCell P c lam u) :
  ∀ j : ↥(Z.doubleCell P c lam u), ReflTransGen (fun j k : ↥(Z.doubleCell P c lam u) => edge (V := Coh (P.system c.χ lam)) (Z.basis P c lam).action (Z.irreducible P c lam) j.val k.val ∨ edge (V := Coh (P.system c.χ lam)) (rightAction P c lam) (Z.irreducible P c lam) j.val k.val) (⟨u, hu⟩ : ↥(Z.doubleCell P c lam u)) j := by
  rintro ⟨v, hv⟩
  exact verma_cell_path Z P c lam u hu v hv.1 hv

end BMSZ.Counting.Continuation.AV.Standards

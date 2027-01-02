import CombUnipotent.Annihilator.DoubleDegree
import Mathlib.Logic.Relation

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- The source of the final arrow is in the same cell if the endpoint returns. -/
theorem verma_cell_internal (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] (u : R.weyl) (j : R.weyl) (k : R.weyl) (hf : Z.below P c lam u j) (e : edge (V := Coh (P.system c.χ lam)) (Z.basis P c lam).action (Z.irreducible P c lam) j k ∨ edge (V := Coh (P.system c.χ lam)) (rightAction P c lam) (Z.irreducible P c lam) j k) (hb : Z.below P c lam k u) : j ∈ Z.doubleCell P c lam u := by
  exact ⟨hf, Relation.ReflTransGen.head e hb⟩

end BMSZ.Counting.Continuation.AV.Standards

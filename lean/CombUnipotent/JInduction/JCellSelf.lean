import CombUnipotent.Annihilator.DoubleDegree
import Mathlib.Logic.Relation

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- The chosen irreducible label belongs to its own double cell. -/
theorem verma_cell_self (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] (u : R.weyl) : u ∈ Z.doubleCell P c lam u := by
  exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩

end BMSZ.Counting.Continuation.AV.Standards

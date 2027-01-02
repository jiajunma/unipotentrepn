import CombUnipotent.Annihilator.DoubleDegree
import Mathlib.Logic.Relation
import CombUnipotent.JInduction.JVermaModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- The range on the subtype equals the image indexed by the cell. -/
theorem verma_cell_range (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight)
    [A : AV.RootAndCentre R] [AV.HighestCharacters Z] (u : R.weyl) :
    Set.range (fun j : ↥(Z.doubleCell P c lam u) =>
      vermaElement Z P c lam ((Z.irreducible P c lam) j.val)) =
      (fun j => vermaElement Z P c lam ((Z.irreducible P c lam) j)) ''
        (Z.doubleCell P c lam u) := by
  apply Set.ext
  intro x
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨j.val, j.property, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, hj⟩, rfl⟩

end BMSZ.Counting.Continuation.AV.Standards

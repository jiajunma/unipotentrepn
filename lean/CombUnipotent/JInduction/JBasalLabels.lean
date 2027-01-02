import Mathlib.Algebra.MonoidAlgebra.Module
import CombUnipotent.JInduction.JBasalModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Flag.Roots Relation
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- Every reachable label lies in the cell or the strict part. -/
theorem verma_cell_labels (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] (u : R.weyl) : {v | Z.below P c lam u v} = Z.doubleCell P c lam u ∪ Z.strictCell P c lam u := by
  apply Set.ext
  intro v
  constructor
  · intro hv
    by_cases h : Z.below P c lam v u
    · exact Or.inl ⟨hv, h⟩
    · exact Or.inr ⟨hv, h⟩
  · intro hv
    rcases hv with h | h
    · exact h.1
    · exact h.1

end BMSZ.Counting.Continuation.AV.Standards

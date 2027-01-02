import CombUnipotent.Annihilator.Detection

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Flag.Roots Relation
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

variable (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight)
  [A : AV.RootAndCentre R] [AV.HighestCharacters Z]

/-- Reachable labels which have no return path to the chosen label. -/
def strictCell (u : R.weyl) : Set R.weyl :=
  {v | Z.below P c lam u v ∧ ¬ Z.below P c lam v u}

/-- The strictly lower subspace in the given coherent family basis. -/
def strictSpan (u : R.weyl) : Submodule ℂ (Coh (P.system c.χ lam)) :=
  basal (V := Coh (P.system c.χ lam)) (Z.irreducible P c lam) (Z.strictCell P c lam u)

end BMSZ.Counting.Continuation.AV.Standards

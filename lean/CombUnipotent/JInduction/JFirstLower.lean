import CombUnipotent.JInduction.JFirstOperator
import CombUnipotent.JInduction.JVermaModel
import CombUnipotent.JInduction.JPowerModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- All strictly lower operators vanish exactly when all strictly lower numerator functions vanish. -/
theorem verma_lower_operators (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [AV.RootAndCentre R] [AV.HighestCharacters Z] (u : R.weyl) (d : ℕ) :
    (∀ e < d, (R.symmetric e).asAlgebraHom (vermaElement Z P c lam (Z.irreducible P c lam u)) = 0) ↔ ∀ e < d, ∀ ν, Z.numerator P c lam u e ν = 0 := by
  constructor
  · intro h e he ν
    exact ((verma_degree_operator_zero Z P c lam u e).mp (h e he)) ν
  · intro h e he
    exact (verma_degree_operator_zero Z P c lam u e).mpr (h e he)

end BMSZ.Counting.Continuation.AV.Standards

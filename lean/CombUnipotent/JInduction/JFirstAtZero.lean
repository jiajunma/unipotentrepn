import CombUnipotent.JInduction.JFirstIff
import CombUnipotent.JInduction.JVermaModel
import CombUnipotent.JInduction.JPowerModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- At degree zero there is only one nonvanishing test. -/
theorem verma_first_degree_zero (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [AV.RootAndCentre R] [AV.HighestCharacters Z] (u : R.weyl) :
    Z.FirstDegree P c lam u 0 ↔ (R.symmetric 0).asAlgebraHom (vermaElement Z P c lam (Z.irreducible P c lam u)) ≠ 0 := by
  rw [verma_first_degree_iff Z P c lam u 0]
  constructor
  · intro h
    exact h.2
  · intro h
    refine ⟨?_, h⟩
    intro e he
    exact (Nat.not_lt_zero e he).elim

end BMSZ.Counting.Continuation.AV.Standards

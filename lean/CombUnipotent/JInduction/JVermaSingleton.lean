import CombUnipotent.JInduction.JVermaModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- An individual Verma basis vector corresponds to the unit singleton. -/
theorem verma_element_basis (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [AV.RootAndCentre R] [AV.HighestCharacters Z] (w : R.weyl) :
    vermaElement Z P c lam ((Z.basis P c lam).b w) = MonoidAlgebra.single w (1 : ℂ) := by
  unfold vermaElement
  apply Module.Basis.constr_basis

end BMSZ.Counting.Continuation.AV.Standards

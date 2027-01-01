import CombUnipotent.JInduction.JVermaSingleton
import CombUnipotent.JInduction.JVermaModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- The algebra element uses the actual Verma coordinates. -/
theorem verma_element_expansion (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [AV.RootAndCentre R] [AV.HighestCharacters Z] [Fintype R.weyl] (z : Coh (P.system c.χ lam)) : vermaElement Z P c lam z = ∑ w : R.weyl, (Z.basis P c lam).b.repr z w • MonoidAlgebra.single w (1 : ℂ) := by
  have h := congrArg (vermaElement Z P c lam)
    ((Z.basis P c lam).b.sum_repr z).symm
  simpa only [map_sum, map_smul, verma_element_basis] using h

end BMSZ.Counting.Continuation.AV.Standards

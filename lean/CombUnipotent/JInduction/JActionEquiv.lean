import Mathlib.Algebra.MonoidAlgebra.Module
import CombUnipotent.JInduction.JVermaSingleton
import CombUnipotent.JInduction.JVermaModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- The Verma map is exactly the equivalence of the two indexed bases. -/
theorem verma_element_equiv (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z]  : vermaElement Z P c lam = ((Z.basis P c lam).b.equiv (MonoidAlgebra.basis R.weyl ℂ) (Equiv.refl R.weyl)).toLinearMap := by
  apply (Z.basis P c lam).b.ext
  intro w
  rw [verma_element_basis]
  simp [Module.Basis.equiv_apply, MonoidAlgebra.basis_apply]

end BMSZ.Counting.Continuation.AV.Standards

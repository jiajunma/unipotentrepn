import CombUnipotent.JInduction.JVermaHomogeneous
import CombUnipotent.JInduction.JVermaModel
import CombUnipotent.JInduction.JPowerModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open BMSZ.Counting.JInduction Wall Module RealTorus.Coherent
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- Pure inputs recover the value before taking the least degree. -/
theorem verma_action_power (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [AV.RootAndCentre R] [AV.HighestCharacters Z] (z : Coh (P.system c.χ lam)) (d : ℕ) (ν : B.Weight) :
    ((R.symmetric d).asAlgebraHom (vermaElement Z P c lam z) (homogeneousInput d ν)).val = Z.matrix P c lam z ((⇑ν : B.h → ℂ)^d) := by
  exact verma_action_homogeneous Z P c lam z d (homogeneousInput d ν)

end BMSZ.Counting.Continuation.AV.Standards

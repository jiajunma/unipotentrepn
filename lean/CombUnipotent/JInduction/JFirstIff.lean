import CombUnipotent.JInduction.JFirstLower
import CombUnipotent.JInduction.JFirstNonzero
import CombUnipotent.JInduction.JVermaModel
import CombUnipotent.JInduction.JPowerModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- The given first degree is exactly the first nonzero homogeneous action of the Verma element. -/
theorem verma_first_degree_iff (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [AV.RootAndCentre R] [AV.HighestCharacters Z] (u : R.weyl) (d : ℕ)  : Z.FirstDegree P c lam u d ↔ (∀ e < d, (R.symmetric e).asAlgebraHom (vermaElement Z P c lam (Z.irreducible P c lam u)) = 0) ∧ (R.symmetric d).asAlgebraHom (vermaElement Z P c lam (Z.irreducible P c lam u)) ≠ 0 := by
  change ((∀ e < d, ∀ ν, Z.numerator P c lam u e ν = 0) ∧
    ∃ ν, Z.numerator P c lam u d ν ≠ 0) ↔ _
  exact (verma_lower_operators Z P c lam u d).symm.and
    (verma_degree_operator_ne Z P c lam u d).symm

end BMSZ.Counting.Continuation.AV.Standards

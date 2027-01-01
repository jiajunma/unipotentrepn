import CombUnipotent.JInduction.JFirstIff
import CombUnipotent.JInduction.JVermaModel
import CombUnipotent.JInduction.JPowerModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- At most one natural number can be the first degree. -/
theorem verma_first_degree_unique (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [AV.RootAndCentre R] [AV.HighestCharacters Z] (u : R.weyl) (d : ℕ) (e : ℕ) (hd : Z.FirstDegree P c lam u d) (he : Z.FirstDegree P c lam u e) : d = e := by
  have hd' := (verma_first_degree_iff Z P c lam u d).mp hd
  have he' := (verma_first_degree_iff Z P c lam u e).mp he
  rcases lt_trichotomy d e with h | h | h
  · exact (hd'.2 (he'.1 d h)).elim
  · exact h
  · exact (he'.2 (hd'.1 e h)).elim

end BMSZ.Counting.Continuation.AV.Standards

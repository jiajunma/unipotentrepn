import CombUnipotent.JInduction.JVermaRead
import CombUnipotent.JInduction.JVermaModel
import CombUnipotent.JInduction.JPowerModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open BMSZ.Counting.JInduction Wall Module RealTorus.Coherent
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- The column calculation recovers the published Verma coefficient sum. -/
theorem verma_action_sum (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [AV.RootAndCentre R] [AV.HighestCharacters Z] [AV.VermaNumbers Z] [Fintype R.weyl] (u : R.weyl) (d : ℕ) (ν : B.Weight) (x : B.h) : powerRead d ((R.symmetric d).asAlgebraHom (vermaElement Z P c lam (Z.irreducible P c lam u))) ν x = ∑ v : R.weyl, (Z.jantzen P c lam u v : ℂ) * (v.val ν x)^d := by
  rw [verma_action_read]
  exact Z.eq_3_10 P c lam u d x ν

end BMSZ.Counting.Continuation.AV.Standards

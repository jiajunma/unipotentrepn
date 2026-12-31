import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import CombUnipotent.Unitary.WittFrame

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open BMSZ.UnitaryFock.Covariant Matrix
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}
variable {A C : Outer m} {B : Sq g}

/-- The residual negative coordinates. -/
theorem frame_right_rest (a b : OuterVec m) (x : V g) (i : Fin g.2.2) :
    inSignature m g a x b (Sum.inr (Fin.natAdd m i)) = x (Sum.inr i) := by
  change Fin.append b (fun j => x (Sum.inr j)) (Fin.natAdd m i) = _
  exact Fin.append_right _ _ i

end BMSZ.TypeA.Induction.Hermitian

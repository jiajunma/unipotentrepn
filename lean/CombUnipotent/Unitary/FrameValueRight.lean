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

/-- The outer negative coordinates. -/
theorem frame_right (a b : OuterVec m) (x : V g) (i : Fin m) :
    inSignature m g a x b (Sum.inr (Fin.castAdd g.2.2 i)) = b i := by
  change Fin.append b (fun j => x (Sum.inr j)) (Fin.castAdd g.2.2 i) = b i
  exact Fin.append_left _ _ i

end BMSZ.TypeA.Induction.Hermitian

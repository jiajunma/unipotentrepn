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

/-- The outer positive coordinates. -/
theorem frame_left (a b : OuterVec m) (x : V g) (i : Fin m) :
    inSignature m g a x b (Sum.inl (Fin.castAdd g.2.1 i)) = a i := by
  change Fin.append a (fun j => x (Sum.inl j)) (Fin.castAdd g.2.1 i) = a i
  exact Fin.append_left _ _ i

end BMSZ.TypeA.Induction.Hermitian

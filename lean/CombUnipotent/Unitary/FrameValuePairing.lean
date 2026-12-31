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

/-- The outer form has a coordinate sum. -/
theorem frame_pairing (a b : OuterVec m) : dualValue a b = (∑ i, a i * conj (b i)) := by
  unfold dualValue dotProduct
  apply Finset.sum_congr rfl
  intro i _
  change conj (b i) * a i = a i * conj (b i)
  exact mul_comm _ _

end BMSZ.TypeA.Induction.Hermitian

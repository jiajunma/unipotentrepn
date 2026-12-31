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

/-- The frame carries the cross pairing to a difference of two squares. -/
theorem frame_addends (u v w z : ℂ) : framePlus u w * conj (framePlus v z) - frameMinus u w * conj (frameMinus v z) = u * conj z + w * conj v := by
  simp only [framePlus, frameMinus, map_add, map_sub, map_div₀, map_ofNat]
  ring

end BMSZ.TypeA.Induction.Hermitian

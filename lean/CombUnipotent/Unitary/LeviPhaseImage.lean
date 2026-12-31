import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import CombUnipotent.Unitary.MixedLevi
import CombUnipotent.Unitary.LeviPhaseCoordinates

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}

/-- Assembled points satisfy the full three-block condition. -/
theorem levi_image (x : (Outer m)ˣ × group g) :
    InLevi m g (assemble m g x) := by
  unfold assemble
  apply (levi_coordinates x.1 x.2.val.1 x.2.val.2).2
  exact x.2.property

end BMSZ.TypeA.Induction.Hermitian

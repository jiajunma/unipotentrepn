import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import CombUnipotent.Unitary.MixedLevi
import CombUnipotent.Unitary.LeviPhaseCovered
import CombUnipotent.Unitary.LeviPhasePhaseUnit

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}

/-- No absolute-value denominator remains on a compact outer block. -/
theorem levi_compact (hg : g.1 = true) (hu : ‖h.val.det‖ = 1) :
    correction m g.1 h = Matrix.GeneralLinearGroup.det h := by
  rw [levi_covered hg]
  exact levi_phase_unit (z := Matrix.GeneralLinearGroup.det h) hu

end BMSZ.TypeA.Induction.Hermitian

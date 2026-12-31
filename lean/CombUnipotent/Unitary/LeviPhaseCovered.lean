import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import CombUnipotent.Unitary.MixedLevi

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}

/-- The covered correction is the phase. -/
theorem levi_covered (hg : g.1 = true) (h : (Outer m)ˣ) :
    correction m g.1 h = unitPhase (Matrix.GeneralLinearGroup.det h) := by
  simp only [correction, hg, if_true, MonoidHom.comp_apply]

end BMSZ.TypeA.Induction.Hermitian

import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import CombUnipotent.Unitary.MixedLevi
import CombUnipotent.Unitary.LeviPhaseKernel

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}

/-- The two sheets over the identity survive in every covered signature. -/
theorem levi_sheets (m : ℕ) (hg : g.1 = true) (z : ℂˣ) :
    InLevi m g (1, 1, z) ↔ z.val = 1 ∨ z.val = -1 := by
  rw [levi_kernel m g z]
  change (Unitary g (1 : Sq g) ∧ Phase g (1 : Sq g) z.val) ↔ _
  have hu : Unitary g (1 : Sq g) := by
    intro v w
    simp
  have hp : Phase g (1 : Sq g) z.val ↔ z.val = 1 ∨ z.val = -1 := by
    simp only [Phase]
    rw [if_pos hg, Matrix.det_one]
    exact sq_eq_one_iff
  constructor
  · rintro ⟨_, hphase⟩
    exact hp.mp hphase
  · intro h
    exact ⟨hu, hp.mpr h⟩

end BMSZ.TypeA.Induction.Hermitian

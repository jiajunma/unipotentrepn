import CombUnipotent.Theory.SiegelTubeTypes

/-! # The actual quaternionic orthogonal series and its Rallis comparison -/

noncomputable section

namespace BMSZ.Theory.SiegelTube
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelFrobenius
open Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open StarExact.IntegralTests
open SiegelSeed Diagonal.Forms
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
open SiegelResidual
variable (P : SiegelProblem)
open GoodIntegral.OscillatorChoice.Rallis


/-- The endpoint of the first positive wall, including rank one. -/
def Transitions : Prop :=
  P.s = .Cstar ∧ Nonempty (Spectrum (SiegelResidual.factor P.factors) (P.xs.sum/2))

theorem parameter (h : P.s = .Cstar) :
    0 < P.xs.sum/2 ∧ P.xs.sum = 2*(P.xs.sum/2) := by
  have hp := P.setup.parity
  have hk := P.setup.size
  simp only [h,reduceCtorEq,↓reduceIte] at hp
  omega

theorem normalization (h : P.s = .Cstar) (i : Characters P.s)
    (t : P.factors.chart.frame.native.large) :
    P.factors.chart.frame.native.char (P.factors.ψ i) t =
      ((Real.sqrt ‖(SiegelLength.plane P.factors.chart.frame.native).det t‖ ^
        (2*(P.xs.sum/2)-1+1) : ℝ) : ℂ) := by
  obtain ⟨hn,hk⟩ := parameter P h
  have hp : (P.xs.sum:ℝ) / 2 = ((P.xs.sum/2 : ℕ):ℝ) :=
    (div_eq_iff (by norm_num)).mpr (by exact_mod_cast (hk.trans (Nat.mul_comm _ _)))
  have he := SiegelCharacter.quaternion_real _ (.inl h) (P.factors.natural i) t
  rw [SiegelCharacter.scalar_is_real _ he,SiegelLength.total,hp,Real.rpow_natCast,
    show 2*(P.xs.sum/2)-1+1 = 2*(P.xs.sum/2) by omega,pow_mul,Real.sq_sqrt (norm_nonneg _)]

theorem unique (h : P.s = .Cstar) (i : Characters P.s) : i = SiegelFactors.first P.s := by
  have ht : ¬ (P.s = .B ∨ P.s = .D) := by rw [h]; decide
  have p := i.isLt
  have q := (SiegelFactors.first P.s).isLt
  simp only [ite_eq_right ht] at p q
  exact Fin.ext (by omega)

theorem length (d : Transitions P) :
    AtMost (SiegelResidual.factor P.factors).τ (P.xs.sum+1) := by
  obtain ⟨h,⟨D⟩⟩ := d
  have he := D.length (P.factors.normalized _) (P.factors.natural _)
  rwa [← (parameter P h).2] at he

theorem bounds (d : Transitions P) : SiegelLength.Bounds P := by
  intro i
  rw [unique P d.1 i]
  simpa only [d.1,SiegelLength.width] using length P d

theorem rallis (d : Transitions P) (c : CW.ClosedRange) (h : LowerFamily.Tests P d.1) :
    P.Rallis :=
  LowerFamily.from_length P d.1 h (length P d) c

theorem endpoint (d : Transitions P) (c : CW.ClosedRange) (hk : P.xs.sum = 2) :
    P.Rallis :=
  rallis P d c (LowerFamily.empty P d.1 hk)

end BMSZ.Theory.SiegelTube

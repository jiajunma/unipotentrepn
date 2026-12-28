import CombUnipotent.Theory.SiegelStepsLength

/-! # Normalization in the compact group cases -/

noncomputable section

namespace BMSZ.Theory.SiegelSteps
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
open SiegelLength

variable (j : Characters P.s)

def determinant (R : ClassicalGroup) : R.native.K →* ℂ :=
  (Moment.determinant (rep R)).comp R.native.K.subtype

theorem determinant_square (R : ClassicalGroup) (a : R.native.K) :
    determinant R a ^ 2 = 1 := by
  rw [sq]
  exact Fock.full_square (rep R a.val)

theorem parameters (h : P.s = .C ∨ P.s = .M ∨ P.s = .Dstar) :
    0 < P.xs.sum / 2 ∧ P.xs.sum = 2 * (P.xs.sum / 2) := by
  have hp := P.setup.parity
  have hk := P.setup.size
  rcases h with e|e|e <;> simp only [e,reduceCtorEq,↓reduceIte] at hp <;> omega

theorem orthogonal (h : P.s = .C ∨ P.s = .M) : P.factors.ψ j = 1 := by
  have ht {s : Kind} {R : ClassicalGroup} {D : Plane R} {ψ : D.P →* ℂ}
      (hh : s = .C ∨ s = .M) (c : D.Character s ψ) : ψ = 1 := by
    rcases hh with rfl|rfl <;> exact MonoidHom.ext c.power
  exact ht h (character _ (P.factors.natural j))

theorem value (h : P.s = .C ∨ P.s = .M ∨ P.s = .Dstar) (t : P.factors.chart.frame.native.large) :
    P.factors.chart.frame.native.char (P.factors.ψ j) t =
      ((‖(plane P.factors.chart.frame.native).det t‖ ^ (P.xs.sum/2) : ℝ) : ℂ) := by
  have hp : (P.xs.sum:ℝ) / 2 = ((P.xs.sum/2 : ℕ):ℝ) :=
    (div_eq_iff (by norm_num)).mpr (by exact_mod_cast ((parameters P h).2.trans (Nat.mul_comm _ _)))
  have he : P.factors.ψ j t = (‖P.factors.ψ j t‖ : ℂ) := by
    rcases h with hc|hm|hd
    · rw [orthogonal P j (.inl hc)]
      simp
    · rw [orthogonal P j (.inr hm)]
      simp
    exact SiegelCharacter.quaternion_real _ (.inr hd) (P.factors.natural j) t
  rw [SiegelCharacter.scalar_is_real _ he,SiegelLength.total,hp,Real.rpow_natCast]

/-- Sahi's character on the opposite Levi. -/
def sahi (t : P.factors.chart.frame.native.large) : ℝ :=
  (Real.sqrt ‖(plane P.factors.chart.frame.native).det t‖)⁻¹

theorem normalization (h : P.s = .Dstar) (t : P.factors.chart.frame.native.large) :
    P.factors.chart.frame.native.char (P.factors.ψ j) t =
      ((sahi P t ^ ((1:ℤ) - (2 * ((P.xs.sum/2 : ℕ):ℤ) + 1)) : ℝ) : ℂ) := by
  have he : (1:ℤ) - (2 * ((P.xs.sum/2 : ℕ):ℤ) + 1) = -((2 * (P.xs.sum/2) : ℕ) : ℤ) := by
    omega
  rw [value P j (.inr (.inr h)),he,zpow_neg,zpow_natCast,sahi,inv_pow,inv_inv,
    pow_mul,Real.sq_sqrt (norm_nonneg _)]

end BMSZ.Theory.SiegelSteps

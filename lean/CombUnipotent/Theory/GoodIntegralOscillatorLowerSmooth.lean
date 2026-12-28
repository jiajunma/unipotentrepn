import CombUnipotent.Theory.GoodIntegralOscillatorLowerPair
import CombUnipotent.Theory.GoodIntegralOscillatorRegularLine

/-! # The smooth dual from one-group smoothing on positive dimensional lower rows -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

variable {S R : ClassicalGroup} {n : ℕ} {Ω : Oscillator (R.G × S.G) n}
open RootDensity ActualMargins
open Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open ClassicalGroup.Family

namespace LowerFamily

open ClassicalGroup.Family.SiegelFactors

variable (Q : SiegelProblem) (hc : Q.s = .Cstar)
open SiegelResidual (reverse)
variable (r : Lower Q.xs)
open Rallis.Opposite

variable (test : Set (Q.R.G → ℂ))

/-- This is a statement about a single unitary representation. It involves
neither its opposite partner nor the scalar principal series. -/
def Regular : Prop :=
  Pair.Regular Q.R.dg test (action Q hc r) (hermitian Q hc r)

theorem smoothing_iff :
    Smoothing Q.R.dg test (fun g ↦ SiegelResidual.row (Z Q hc) (reverse r) g)
      (bilinear Q hc r).flip ↔ Regular Q hc (reverse r) test :=
  Pair.smoothing_iff (b := action Q hc (reverse r)) (H := hermitian Q hc (reverse r))
    (conjugacy Q hc r) Q.R.dg test

theorem regular_line (hk : Q.xs.sum = 2) : Regular Q hc r test := by
  obtain ⟨e⟩ := SiegelCharacter.lower_line (Z Q hc) hk r
  exact Pair.line (b := action Q hc r) Q.R.dg test e (metric_of_tests Q hc (empty Q hc hk) r)

variable (h : Tests Q hc) (hs : 2 < Q.xs.sum → ∀ r, Regular Q hc r test)

include hs in
theorem smooth :
    Smoothing Q.R.dg test (fun g ↦ SiegelResidual.row (Z Q hc) (reverse r) g)
      (bilinear Q hc r).flip := by
  apply (smoothing_iff Q hc r test).mpr
  rcases Q.setup.size.eq_or_lt with hk|hk
  · exact regular_line Q hc _ test hk.symm
  exact hs hk _

def duality : SiegelResidual.SmoothDual (Z Q hc) r test where
  C := bilinear Q hc r
  paired := paired Q hc r h
  smooth := smooth Q hc r test hs

def line_duality (hk : Q.xs.sum = 2) : SiegelResidual.SmoothDual (Z Q hc) r test :=
  duality Q hc r test (empty Q hc hk) fun he ↦ (hk.not_gt he).elim

end LowerFamily
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral

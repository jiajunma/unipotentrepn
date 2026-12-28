import CombUnipotent.Theory.GoodIntegralOscillatorCWRank
import CombUnipotent.Theory.SiegelPowersAll

/-! # One length criterion for all quaternionic symplectic ranks -/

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
open Rallis.Opposite
open SiegelResidual SiegelFrobenius

theorem from_length (h : Tests Q hc)
    (length : AtMost (SiegelResidual.factor Q.factors).τ (Q.xs.sum + 1))
    (c : CW.ClosedRange) : Q.Rallis :=
  by_cw Q hc h (SiegelBoundary.lower Q hc (Z Q hc)) (SiegelBoundary.upper Q)
    (SiegelPowers.separate Q (c.upper Q.factors))
    (SiegelPowers.disjoint Q hc (Z Q hc) (matched Q hc) (simple_of_tests Q hc h)
      (c.data Q.factors (Z Q hc))) length c

include hc in
theorem at_two (hk : Q.xs.sum = 2)
    (length : AtMost (SiegelResidual.factor Q.factors).τ 3)
    (c : CW.ClosedRange) : Q.Rallis :=
  from_length Q hc (empty Q hc hk) (by rwa [hk]) c

include hc in
theorem two_upper (hk : Q.xs.sum = 2)
    (length : AtMost (SiegelResidual.factor Q.factors).τ 3)
    (c : CW.ClosedRange) : SiegelCharacter.Upper Q.factors := by
  obtain ⟨m⟩ := Directional.native_multiplication Q.factors.chart
  have hd := Directional.induced_first (chart Q.factors) m (Q.factors.natural _).continuous
  exact ((SiegelCharacter.endpoint_iff Q.factors hk Q.setup hc hd.weak).mp
    (at_two Q hc hk length c)).2

end LowerFamily
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral

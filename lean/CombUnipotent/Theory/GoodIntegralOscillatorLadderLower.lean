import CombUnipotent.Theory.GoodIntegralOscillatorLadderStrict
import CombUnipotent.Theory.GoodIntegralOscillatorOrbitalRallis

/-! # The lower quaternionic family needs only ordinary Howe finiteness -/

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


open ClassicalGroup.Family
namespace LowerFamily
variable (P : SiegelProblem) (hc : P.s = .Cstar)

/-- The ordinary full theta module, with no scalar product or
irreducibility conclusion in the input. -/
def Ordinary :=
  2 < P.xs.sum → ∀ j : Lower P.xs, FiniteHowe ((Z P hc).d j).ambient

theorem ordinary_of_tests (ht : Tests P hc) : Ordinary P hc := by
  intro _ j
  obtain ⟨T⟩ := SiegelBoundary.lower P hc (Z P hc) j
  exact Orbital.finite_howe T P.factors.chart.frame.native.decompose
    (simple_of_tests P hc ht j)

theorem tests_of_ordinary (hh : Ordinary P hc) : Tests P hc := by
  intro hk j
  exact Orbital.model_of_finite (SiegelVacuum.lower (Z P hc) P.setup P.factors.k hc j)
    ((Z P hc).phase j) (problem P hc hk j).appears (.inl ((Z P hc).kind j))
    (SiegelSeed.nativeFrame P.factors.chart.frame.native) (hh hk j)

theorem tests_iff_ordinary : Tests P hc ↔ Ordinary P hc :=
  ⟨ordinary_of_tests P hc,tests_of_ordinary P hc⟩

theorem simple_of_ordinary (hh : Ordinary P hc) : SiegelResidual.Simple (Z P hc) :=
  simple_of_tests P hc (tests_of_ordinary P hc hh)

theorem of_ordinary (hh : Ordinary P hc) (c : CW.ClosedAt P.R) : P.Rallis :=
  of_simple P hc (simple_of_ordinary P hc hh) c

theorem of_ordinary_full (hh : Ordinary P hc) (c : CW.FullAt P.R) : P.Rallis :=
  of_simple_full P hc (simple_of_ordinary P hc hh) c

theorem exact_of_ordinary (hh : Ordinary P hc) (c : CW.ClosedRange)
    (i : Characters P.s) (r : ℕ) :
    SiegelResidual.AtMost (P.factors.series i).τ r ↔ P.xs.sum+1 ≤ r :=
  exact_of_simple P hc (simple_of_ordinary P hc hh) c i r

end LowerFamily
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral

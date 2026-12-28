import CombUnipotent.Theory.GoodIntegralOscillatorCWReduced
import CombUnipotent.Theory.SiegelLengthRealization

/-! # Rallis comparison from HC extension and single-series length on one group -/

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

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open StarExact.IntegralTests
open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms

namespace CW

open SiegelFrobenius SiegelResidual
open Family.SiegelFactors

namespace FullAt

open SiegelLength

variable (P : SiegelProblem)

/-- The coordinate and scalar bounds use only the target representations
of this particular problem. -/
theorem rallis_of_bounds (c : FullAt P.R) (h : Bounds P)
    (tests : ∀ hc : P.s = .Cstar, LowerFamily.Tests P hc) : P.Rallis := by
  by_cases hc : P.s = .Cstar
  · exact LowerFamily.by_full P hc (tests hc) (SiegelLength.star P hc h) c
  have pr : Coordinate P := fun _ j ↦ c.coordinate P.factors j
  exact (SiegelTypes.by_length P hc (c.upper P.factors) (SiegelPowers.upper P)
    (SiegelLength.product P pr h)).rallis

theorem rallis (c : FullAt P.R) (h : LengthAt P.R)
    (tests : ∀ hc : P.s = .Cstar, LowerFamily.Tests P hc) : P.Rallis :=
  c.rallis_of_bounds P (bounds_at P h) tests

theorem endpoint (c : FullAt P.R) (h : LengthAt P.R) (hk : P.xs.sum = 2) : P.Rallis :=
  c.rallis P h fun hc ↦ LowerFamily.empty P hc hk

theorem direct (c : FullAt P.R) (h : LengthAt P.R) (hs : P.s ≠ .Cstar) : P.Rallis :=
  c.rallis P h fun hc ↦ (hs hc).elim

end FullAt
end CW
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral

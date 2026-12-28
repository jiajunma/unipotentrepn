import CombUnipotent.Theory.GoodIntegralOscillatorSmallDSpectrum
import CombUnipotent.Theory.GoodIntegralOscillatorSmallDProjection

/-! # The even orthogonal endpoint and both rank-one comparisons on one group -/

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


open ClassicalSpace
open Analysis.SectionTen.Moment
open Complex (I)
open Module SiegelSeed SiegelCircle

namespace SmallD

open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open Family.SiegelFactors
attribute [local instance] dk_left dk_inv locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large

variable (P : SiegelProblem) (hd : P.s = .D) (hk : P.xs.sum = 2)

include hd

theorem of_bounds (b : SiegelLength.Bounds P)
    (c : SiegelFrobenius.ClosedSum P.factors) : P.Rallis :=
  (SiegelTypes.by_length P (by rw [hd]; decide) c (SiegelPowers.upper P)
    (SiegelLength.product P (EvenSign.coordinate P hd) b)).rallis

include hk

theorem rallis (c : SiegelFrobenius.ClosedSum P.factors) : P.Rallis :=
  of_bounds P hd (bounds P hd hk) c

end SmallD

open ClassicalGroup.Family
variable (P : SiegelProblem) (hs : P.s = .Cstar ∨ P.s = .D) (hk : P.xs.sum = 2)
include hs hk

theorem linear_endpoints (c : SiegelFrobenius.ClosedSum P.factors) : P.Rallis :=
  hs.elim (fun h ↦ Circle.rallis P h hk c) (fun h ↦ SmallD.rallis P h hk c)

theorem CW.FullAt.linear_endpoints (c : CW.FullAt P.R) : P.Rallis :=
  Rallis.linear_endpoints P hs hk (c.upper P.factors)

theorem CW.ClosedAt.linear_endpoints (c : CW.ClosedAt P.R) : P.Rallis :=
  Rallis.linear_endpoints P hs hk (c (CW.upper_module P.family) (CW.series_module P.factors))

end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral

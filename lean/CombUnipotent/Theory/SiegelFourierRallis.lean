import CombUnipotent.Theory.SiegelFourierCircle

/-! # The exceptional rank-one sequence needs only Harish-Chandra inputs -/

noncomputable section

namespace BMSZ.Theory.SiegelFourier
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open ClassicalSpace Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open OrthogonalSum
open Analysis.SectionTen.Moment.Fock.Schrodinger
open Complex (I)

open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open QuotientDual StarExact Family Family.SiegelFactors
attribute [local instance] model_poly polynormable_quotient first_quotient full_smul
  dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable (P : SiegelProblem)

/-- Infinitesimal actions on the actual compact-finite vectors and the
Harish-Chandra equivalence for the indicated globalizations. -/
structure HC where
  source : ∀ i, SiegelRankOne.Compact P.R (P.family.action i)
  target : SiegelRankOne.Compact P.R (SiegelRankOne.principal P).τ
  stable : ∀ i, (source i).Realizes
  globalization : SiegelRankOne.Globalization source target

namespace HC

variable {P} (H : HC P) (hc : P.s = .Cstar) (hk : P.xs.sum = 2)

def data (hc : P.s = .Cstar) (hk : P.xs.sum = 2) : SiegelRankOne.Data P where
  source := H.source
  target := H.target
  stable := H.stable
  globalization := H.globalization
  circle := circle (P.factors.normalized (first P.s)) P.setup hc hk
    (P.factors.natural (first P.s)) H.target

include H hc hk

theorem upper : SiegelCharacter.Upper P.factors := SiegelCircle.upper (H.data hc hk) hc hk

theorem rallis : P.Rallis := SiegelEmpty.rallis (H.data hc hk) hc hk

end HC

end BMSZ.Theory.SiegelFourier

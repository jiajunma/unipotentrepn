import CombUnipotent.Theory.SiegelTypesOpposite

/-! # Comparison from oscillator tests and classical length or generation -/

noncomputable section

namespace BMSZ.Theory.SiegelTypes
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelFrobenius
attribute [local instance] model_poly polynormable_quotient first_quotient full_smul full_t2
  dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
variable (P : SiegelProblem)

theorem by_length (hs : P.s ≠ .Cstar) (hc : ClosedSum P.factors) (ha : Mutual P)
    (hl : SiegelResidual.AtMost (act P.factors) (SiegelCriterion.length P.s P.xs.sum)) :
    SiegelCriterion.Models P :=
  .by_length hs (SiegelBoundary.upper P) hc (separate P (closed_of_sum _ hc) ha) hl

theorem by_generation (hs : P.s ≠ .Cstar) (hc : ClosedSum P.factors) (ha : Mutual P)
    (hg : Generate P.factors) : SiegelCriterion.Models P :=
  .by_generation hs (SiegelBoundary.upper P) hc (separate P (closed_of_sum _ hc) ha) hg

theorem quaternionic (hd : P.s = .Dstar) (hc : ClosedSum P.factors)
    (hi : Positive.Irreducible (fun g ↦ (act P.factors g).toLinearMap)) :
    SiegelCriterion.Models P :=
  .quaternionic hd (SiegelBoundary.upper P) hc hi

open SiegelResidual
theorem residual (hc : P.s = .Cstar) (Z : P.family.Residue (Lower P.xs))
    (hm : Mutual P) (ho : Smaller P Z)
    (hs : SignsMatch Z) (hi : Simple Z) {test : Set (P.R.G → ℂ)}
    (hd : ∀ j, SmoothDual Z j test) (hf : Factor P.factors test)
    (hC : ClosedData P.factors Z)
    (hl : AtMost (SiegelResidual.factor P.factors).τ (P.xs.sum+1)) :
    SiegelCriterion.Models P :=
  .residual hc Z ⟨SiegelBoundary.lower P hc Z,SiegelBoundary.upper P,hs,hi,test,hd,hf,hC,
    separate P (closed_of_sum _ hC.upper) hm,opposite P Z hc hi hC ho,hl⟩

end BMSZ.Theory.SiegelTypes

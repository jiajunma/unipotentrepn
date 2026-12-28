import CombUnipotent.Theory.SiegelPowersRowParity

/-! # Length bounds and closure now suffice for the ordinary orthogonal rows -/

noncomputable section

namespace BMSZ.Theory.SiegelPowers.Signatures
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
variable (P : SiegelProblem) (hc : P.s = .Cstar)
  (Z : P.family.Residue (Lower P.xs)) (hm : SignsMatch Z) (r : Lower P.xs)

variable (hE : Exclusion)
include hE
theorem separate (hs : P.s = .B ∨ P.s = .D ∨ P.s = .Cstar)
    (h : Closed P.factors) : Separate P.factors :=
  SiegelTypes.separate P h (mutual_upper P hs hE)

theorem orthogonal (hs : P.s = .B ∨ P.s = .D) (h : ClosedSum P.factors)
    (hl : AtMost (act P.factors) (P.xs.sum + 1)) :
    SiegelCriterion.Models P := by
  have h' : P.s ≠ .Cstar := by rcases hs with e|e <;> simp [e]
  refine SiegelTypes.by_length P h' h (mutual_upper P (hs.imp_right Or.inl) hE) ?_
  rcases hs with e|e <;> simpa only [SiegelCriterion.length,e] using hl

include hc hm
theorem opposite (hi : Simple Z) (hC : ClosedData P.factors Z) :
    OppositeTypes P.factors Z :=
  SiegelTypes.opposite P Z hc hi hC (smaller P hc Z hm hE)

theorem residual (hi : Simple Z) {test : Set (P.R.G → ℂ)}
    (hd : ∀ j, SmoothDual Z j test) (hf : Factor P.factors test)
    (hC : ClosedData P.factors Z)
    (hl : AtMost (SiegelResidual.factor P.factors).τ (P.xs.sum+1)) :
    SiegelCriterion.Models P :=
  SiegelTypes.residual P hc Z (mutual_upper P (.inr (.inr hc)) hE)
    (smaller P hc Z hm hE) hm hi hd hf hC hl

end BMSZ.Theory.SiegelPowers.Signatures

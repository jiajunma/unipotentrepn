import CombUnipotent.Theory.SiegelCriterionLength

/-! # Comparison from oscillator distributions and classical structure inputs -/

noncomputable section

namespace BMSZ.Theory.SiegelCriterion
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open SiegelFrobenius

attribute [local instance] model_poly polynormable_quotient first_quotient full_smul full_t2
  dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

/-- Alternative sets of sufficient data in the precise normalizations of
Lemma 7.9. No constructor requests a map between the two sides. -/
inductive Models (P : SiegelProblem) : Prop
  | by_length (hs : P.s ≠ .Cstar) (h : Boundary P.factors) (hc : ClosedSum P.factors)
      (ha : Separate P.factors)
      (hl : SiegelResidual.AtMost (act P.factors) (length P.s P.xs.sum))
  | by_generation (hs : P.s ≠ .Cstar) (h : Boundary P.factors) (hc : ClosedSum P.factors)
      (ha : Separate P.factors) (hg : Generate P.factors)
  | quaternionic (hs : P.s = .Dstar) (h : Boundary P.factors) (hc : ClosedSum P.factors)
      (hi : Positive.Irreducible (fun g ↦ (act P.factors g).toLinearMap))
  | endpoint (hs : P.s = .Cstar) (hk : P.xs.sum = 2) (hc : SiegelFourier.HC P)
  | residual (hs : P.s = .Cstar) (Z : P.family.Residue (Lower P.xs))
      (h : SiegelResidual.Data P.factors Z)

theorem Models.rallis {P : SiegelProblem} (h : Models P) : P.Rallis := by
  cases h with
  | by_length hs d c a l => exact direct P.factors hs d c a l
  | by_generation hs d c a g => exact SiegelFrobenius.direct P.factors hs d c a g
  | quaternionic hs d c i => exact dstar P.factors hs d c i
  | endpoint hs hk hc => exact hc.rallis hs hk
  | residual hs Z h => exact SiegelResidual.rallis P hs Z h

end BMSZ.Theory.SiegelCriterion

import CombUnipotent.Theory.SiegelTypesSocle

/-! # Removing the reciprocal-series socle assumptions -/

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
open SiegelResidual Diagonal.Forms
variable (P : SiegelProblem) (Z : P.family.Residue (Lower P.xs))


theorem opposite (hc : P.s = .Cstar) (h : Simple Z) (hC : ClosedData P.factors Z)
    (hs : Smaller P Z) : OppositeTypes P.factors Z := by
  rintro L ⟨B⟩ N hN r hr
  have hl := hC.lower L ⟨B⟩
  constructor
  · intro j hj
    obtain ⟨v,hv,hu,ha⟩ := smaller_lift P Z B hN hr hc h hl (lower_cont Z j) hj
    exact (hs r v hv hu).1 j ha
  intro i hi
  have he : Continuous (reciprocal (weight P.family i)) :=
    (regular P.family i).comp continuous_inv
  obtain ⟨v,hv,hu,ha⟩ := smaller_lift P Z B hN hr hc h hl he hi
  exact (hs r v hv hu).2 i ha

end BMSZ.Theory.SiegelTypes

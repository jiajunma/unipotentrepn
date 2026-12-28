import CombUnipotent.Theory.GoodIntegralOscillatorCWFamily

/-! # One closed-image theorem for all six Siegel comparisons -/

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

namespace ClosedRange

variable (h : ClosedRange)
  {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} (P : F.SiegelFactors) (Z : F.Residue (Lower xs))

include h

/-- Simultaneous upper closed image in all types, including the determinant twists. -/
theorem upper : ClosedSum P :=
  h (upper_module F) (series_module P)

/-- Closed image into every reciprocal scalar realization. -/
theorem lower (L : Sections R) (hb : Nonempty (Dual P L)) : ClosedLower Z L := by
  obtain ⟨b⟩ := hb
  exact fun r ↦ h (.lift (Z.d r) (Z.phase r)) (dual_module P b)

/-- Closed projections for the first principal factor and the lower sum. -/
theorem projections :
    Relation.ClosedProjections (SiegelResidual.factor P).τ Z.action :=
  h.relations (factor_module P) (lower_module Z)

theorem data : ClosedData P Z :=
  ⟨h.upper P,h.lower P Z,Relation.images (h.projections P Z)⟩

end ClosedRange
end CW
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral

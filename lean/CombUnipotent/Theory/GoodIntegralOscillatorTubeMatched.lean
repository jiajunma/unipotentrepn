import CombUnipotent.Theory.GoodIntegralOscillatorTubeQuotient

/-! # The standard skew matrix realization needs only a compact picture -/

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


namespace Tube
open Module ClassicalGroup.Family
open SiegelBarrier (Simple Stable Coefficient)
open Fischer Fischer.Skew Fischer.Skew.Compact Fischer.Skew.Compact.Casimir
open ClassicalGroup.Family.SiegelFactors

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}
open SiegelSeed
open scoped Matrix
open Analysis.OpenCell.Compact
open Analysis.Polar.Lie (real)
open ClassicalSpace
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
attribute [local instance] dk_left dk_inv locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large
open Complex (I)
open Analysis.Symplectic.OrthogonalSum

namespace GradeBasis
variable (e : GradeBasis R n)

def adapted (D : Picture B n) (h : ∀ x, D.coords x = e.Z u x) : D.Adapted where
  toFrame := e.frame u
  quotient x := by
    rw [h]
    exact e.quotient u x
  compact := e.character u

end GradeBasis

open SiegelResidual (chart)
variable (P : SiegelProblem)

def CoordinateData : Prop :=
  P.s = .Cstar ∧ ∃ (e : GradeBasis P.R (P.xs.sum/2))
    (D : Picture (chart P.factors) (P.xs.sum/2)),
      (∀ x, D.coords x = e.Z P.factors.chart x) ∧ Nonempty D.Types

theorem standard (d : CoordinateData P) : StandardData P := by
  obtain ⟨hc,e,D,he,h⟩ := d
  exact ⟨hc,D,h,e.adapted D he,⟨e.standard _⟩⟩

theorem coordinate_bounds (d : CoordinateData P) : SiegelLength.Bounds P :=
  standard_bounds P (standard P d)

end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral

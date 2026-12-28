import CombUnipotent.Theory.GoodIntegralOscillatorTubeSection

/-! # Reduction to compact highest weights in the explicit section model -/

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
open Analysis.OpenCell.Compact
open MvPolynomial
variable (B : ScalarSection u ψ L) (hc : s = .Cstar) (hψ : u.frame.native.Natural ψ)

include hc hψ in
theorem polynomial_coordinates (x : R.native.K) : (e.picture B hc hψ).coords x = e.Z u x :=
  Matrix.ext fun _ _ ↦ rfl

end GradeBasis

open SiegelResidual (chart)
variable (P : SiegelProblem)

def Classification : Prop :=
  ∃ (hc : P.s = .Cstar) (e : GradeBasis P.R (P.xs.sum/2)),
    Nonempty (e.picture (chart P.factors) hc (P.factors.natural _)).Types

theorem coordinates (h : Classification P) : CoordinateData P := by
  obtain ⟨hc,e,ht⟩ := h
  exact ⟨hc,e,_,e.polynomial_coordinates _ _ _,ht⟩

theorem classified (h : Classification P) : Registered P :=
  compact_series P (standard P (coordinates P h))

theorem classified_bound (h : Classification P) : SiegelLength.Bounds P :=
  bounds P (classified P h)

theorem classified_rallis (h : Classification P) (c : CW.ClosedRange)
    (e : LowerFamily.Tests P (classified P h).1) : P.Rallis :=
  rallis P (classified P h) c e

end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral

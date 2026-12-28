import CombUnipotent.Theory.GoodIntegralOscillatorTubeExhaustive
import CombUnipotent.Theory.SiegelTubeExact
import CombUnipotent.Theory.GoodIntegralOscillatorCWRallis

/-! # The scalar length bound for every quaternionic symplectic row -/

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

open SiegelResidual (chart AtMost)
variable (P : SiegelProblem)

theorem classification (hc : P.s = .Cstar) : Classification P := by
  obtain ⟨e⟩ := GradeBasis.exists_basis (F := P.family) (k := P.factors.k)
    P.setup hc (SiegelTube.parameter P hc).2
  exact ⟨hc,e,⟨e.compactTypes (chart P.factors) hc (P.factors.natural _)⟩⟩

theorem complete_transitions (hc : P.s = .Cstar) : SiegelTube.Transitions P :=
  transitions P (classified P (classification P hc))

theorem complete_length (hc : P.s = .Cstar) :
    AtMost (SiegelResidual.factor P.factors).τ (P.xs.sum+1) :=
  SiegelTube.length P (complete_transitions P hc)

theorem complete_bounds (hc : P.s = .Cstar) : SiegelLength.Bounds P :=
  classified_bound P (classification P hc)

theorem complete_rallis (hc : P.s = .Cstar) (c : CW.FullAt P.R) (h : LowerFamily.Tests P hc) :
    P.Rallis :=
  c.rallis_of_bounds P (complete_bounds P hc) fun _ ↦ h

theorem complete_exact (hc : P.s = .Cstar) (c : CW.ClosedRange) (h : LowerFamily.Tests P hc)
    (i : Characters P.s) (r : ℕ) :
    AtMost (P.factors.series i).τ r ↔ P.xs.sum+1 ≤ r := by
  simpa only [hc,SiegelLength.width] using
    SiegelTube.exact_length P (complete_transitions P hc) c h i r

end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral

import CombUnipotent.Theory.GoodIntegralOscillatorTubeCompact

/-! # Only compact sections and Gram matrices remain for the skew tube series -/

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
variable {E : SiegelGraph.Frame u (Point (Fin n))}

open SiegelResidual (chart)
variable (P : SiegelProblem)

def StandardData : Prop :=
  P.s = .Cstar ∧ ∃ D : Picture (chart P.factors) (P.xs.sum / 2),
    Nonempty D.Types ∧ ∃ H : D.Adapted, Nonempty (Standard H.toFrame)

theorem defining (d : StandardData P) : DefiningData P := by
  obtain ⟨hc,D,ht,H,⟨h⟩⟩ := d
  exact ⟨hc,D,ht,H.congruences h,H,fun i c ↦
    ⟨H.realize h (P.family.phase P.factors.k).large i c⟩⟩

theorem compact_series (d : StandardData P) : Registered P :=
  register P (graph_data P (defining P d))

theorem standard_bounds (d : StandardData P) : SiegelLength.Bounds P :=
  bounds P (compact_series P d)

theorem standard_rallis (d : StandardData P) (c : CW.ClosedRange)
    (e : LowerFamily.Tests P d.1) : P.Rallis :=
  rallis P (compact_series P d) c e

end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral

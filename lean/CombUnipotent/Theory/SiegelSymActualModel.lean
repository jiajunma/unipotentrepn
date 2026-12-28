import CombUnipotent.Theory.SiegelSymActualBoosts

/-! # Unconditional transition models for both orthogonal rows -/

noncomputable section

namespace BMSZ.Theory.SiegelSymGeometry
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace
open GoodIntegral.OscillatorChoice.Rallis
open GoodIntegral.OscillatorChoice
attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

open Module ClassicalGroup.Family
open SiegelBarrier (Simple Stable Coefficient Weight)
open ClassicalGroup.Family.SiegelFactors
open SiegelSymSpectrum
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
open GradeBasis
open SiegelCharacter (determinant sign)
open SiegelFrobenius (weight)
open SiegelGraph (Tangent)
open GoodIntegral
open SiegelSymmetric (Slot)
open Fischer.Variation (rate chain rate_combine)
open MvPolynomial
open SiegelSymCasimir (edge quadratic direction)

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}


namespace GradeBasis
variable (e : GradeBasis R n)
variable (B : ScalarSection u ψ L) (T : Twist u ψ)

def adapted : Adapted (e.picture B T) where
  toFrame := e.frame u
  quotient := e.quotient u
  compact := e.character u

def model (C : R.CoverData) (hs : Setup s xs q) (hr : s = .B ∨ s = .D)
    (hψ : u.frame.native.Natural ψ) {α d : ℕ}
    (h : ∀ x, T.χ x ^ 4 = delta R x ^ α)
    (hn : n + 1 = xs.sum) (hd : 2*d = xs.sum + α) : CompactModel B n d :=
  e.compact B T ((e.adapted B T).boosts (e.standard u) C hs hr hψ rfl h hn hd)

end GradeBasis

variable (P : SiegelProblem)

theorem charts (hr : P.s = .B ∨ P.s = .D) : SiegelSymSpectrum.Charts P := by
  intro i
  obtain ⟨α,ha,T,hT⟩ := parameters P i hr
  obtain ⟨e⟩ := basis P hr
  have hs := P.setup.size
  have hp := (SiegelBarrier.shift_parameter P ha).1
  exact ⟨α,ha,⟨e.model (P.factors.normalized i) T (P.family.phase P.factors.k).large
    P.setup hr (P.factors.natural i) hT (by omega) (by omega)⟩⟩

theorem transitions (hr : P.s = .B ∨ P.s = .D) : SiegelBarrier.Transitions P :=
  SiegelSymSpectrum.transitions P (charts P hr)

theorem bounds (hr : P.s = .B ∨ P.s = .D) : SiegelLength.Bounds P :=
  SiegelSymSpectrum.bounds P (charts P hr)

theorem rallis (hr : P.s = .B ∨ P.s = .D) (c : CW.ClosedRange) : P.Rallis :=
  SiegelBarrier.rallis P (transitions P hr) c

end BMSZ.Theory.SiegelSymGeometry

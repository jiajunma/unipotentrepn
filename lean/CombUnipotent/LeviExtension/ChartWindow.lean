import CombUnipotent.LeviExtension.ChartRegular
import CombUnipotent.LeviExtension.ChartCharacter
import CombUnipotent.Theory.WavefrontVerticalWindow
import CombUnipotent.Theory.WavefrontKCoordinates

/-! # A common compact window and single-group limits on an actual pair -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Analysis.QuotientDual Analysis.OpenCell.Kernel
open MeasureTheory Filter Topology
open WavefrontRow.Incidence.Germs WavefrontRow.Incidence.Germs.Column
open scoped Classical ContDiff ComplexConjugate
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity Analysis.Positive GoodIntegral.Directional WavefrontRow

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {i k : Cases s xs} {Z : Weak.Diagrams A U R s xs q i} {u : Z.family.Coordinates k}
  {E H : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
  [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
  [PolynormableSpace ℂ H]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (H →L[ℂ] H)} {B : Pairing E H}
  {ψ : u.frame.native.large →* ℂ} {Y : Sections U}
  (r : SmoothPair A π σ B) (hψ : u.frame.native.Natural ψ)
  (a : InducedCharts π σ u ψ Y)

  (d : TraceTests u) (p : WavefrontRow.Pair Z u π Y.τ)

omit [FirstCountableTopology E] [CompleteSpace E] [PolynormableSpace ℂ H]

/-- The two test amplitudes use the same compact part of the Levi
after restriction. Integrate the regular character on this window. -/
theorem ordinary_chart (hs : Column.Regular (canonicalMeasure u d).dl d.source
      (inducing u π ψ r.genuine hψ))
    (hc : ∀ φ : d.source.test, HasCompactSupport φ.val)
    (e : (chart_character r hψ d p).Expansions) :
    (chart_character r hψ d p).Ordinary := by
  obtain ⟨M,hM⟩ := e
  obtain ⟨S,hS,hW⟩ := test_window u d (fun _ : Unit ↦ inducing u π ψ r.genuine hψ)
    (fun _ ↦ sectionAction Y) hc M.A M.B
  refine ⟨M.cut hW,fun j hj ↦ ?_⟩
  exact ⟨⟨regular_on_compact hs hS (M.cut_support hW),(hM j hj).1⟩,(hM j hj).2⟩

/-- Matched orbital measures and the distributional Fourier limit
are obtained from the separate one-group hypotheses. -/
theorem single_chart (hs : Column.Regular (canonicalMeasure u d).dl d.source
      (inducing u π ψ r.genuine hψ))
    (hc : ∀ φ : d.source.test, HasCompactSupport φ.val) (h : Setup s xs q)
    (l : (chart_character r hψ d p).SingleLimits) :
    (chart_character r hψ d p).Ordinary := by
  let Q := chart_character r hψ d p
  have m := Q.matched_of_single (ranges u h).1 (middle_dimension u h) (ranges u h).2 l
  exact ordinary_chart r hψ d p hs hc (Q.of_matched m)

end BMSZ.Theory.LeviExtension

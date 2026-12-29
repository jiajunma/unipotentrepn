import CombUnipotent.LeviExtension.ChartRegular

/-! # Extension of the trace calculation from compactly finite tests -/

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

include a p

/-- The given good filtration ensures that the two convolution
operators can be compared on finite rank columns. -/
theorem regular_bifinite
    (hs : Column.FiniteRule (canonicalMeasure u d).dl d.source (inducing u π ψ r.genuine hψ))
    (ht : Column.FiniteRule U.dg d.target (sectionAction Y))
    (f : d.target.test) (hl : LeftSmooth f.val) (hb : Bifinite U.native.K f.val) :
    d.target.trace (sectionAction Y) f =
      d.source.trace (inducing u π ψ r.genuine hψ) (d.constant u f) := by
  have : SeparatingDual ℂ E := Moment.separating
  exact bifinite_formula u d (canonicalMeasure u d) π ψ r.genuine hψ
    (vector_chart r hψ a).some r.strong (a.strong r hψ)
    (section_admissible Y (b := (Z.phase i).target) p.right)
    hs ht f hl hb

/-- Extend the comparison to all tests by the order-zero bounds on
compact sets on the two groups. -/
theorem regular_trace (hs : RegularInputs r hψ d Y)
    (test : TestConvention U.dk d.target) (f : d.target.test) :
    d.target.trace (sectionAction Y) f =
      d.source.trace (inducing u π ψ r.genuine hψ) (d.constant u f) := by
  have rs : Column.Regular (canonicalMeasure u d).dl d.source
      (inducing u π ψ r.genuine hψ) := hs.1.1
  have rt : Column.Regular U.dg d.target (sectionAction Y) :=
    hs.2.1
  have bs := constant_order u d (Column.Regular.bound _ _ _ rs)
  have bt := Column.Regular.bound _ _ _ rt
  apply sub_eq_zero.mp
  apply Column.extend U.dk test d.cont d.compact (bt.sub bs) _ f
  intro f' hf'
  exact sub_eq_zero.mpr (regular_bifinite r hψ a d p hs.1.2 hs.2.2 f' (test.1 f') hf')

end BMSZ.Theory.LeviExtension

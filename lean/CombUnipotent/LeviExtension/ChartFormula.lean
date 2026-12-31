import CombUnipotent.LeviExtension.ChartTrace
import CombUnipotent.Theory.WavefrontGermParabolic

/-! # The constant term formula from the compact diagonal -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Analysis.QuotientDual Analysis.OpenCell.Kernel
open MeasureTheory Filter Topology
open WavefrontRow.Incidence.Germs
open scoped Classical ContDiff ComplexConjugate
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity Analysis.Positive GoodIntegral.Directional WavefrontRow

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs} {u : F.Coordinates k}
  {E H : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
  [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
  [PolynormableSpace ℂ H]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (H →L[ℂ] H)} {B : Pairing E H}
  {ψ : u.frame.native.large →* ℂ} {Y : Sections U}
  (r : SmoothPair A π σ B) (hψ : u.frame.native.Natural ψ)
  (a : InducedCharts π σ u ψ Y)

variable {i : Cases s xs} {Z : Weak.Diagrams A U R s xs q i}
  (d : TraceTests u)

variable {D : LocalData} [hNuclearTrace : Fact (LocalData.NuclearTraceOn D)]
  [hKernelExpansion : Fact (LocalData.KernelExpansionOn D)] (V : VectorSection u ψ π Y)

include a

/-- The normalized trace on the chart equals the trace of the constant
term on its Levi. Both traces evaluate the same compact diagonal. -/
theorem chart_trace (t : TraceInputs r hψ a d D V) (f : d.target.test) :
    d.target.trace (sectionAction Y) f =
      d.source.trace (inducing u π ψ r.genuine hψ) (d.constant u f) := by
  have : SeparatingDual ℂ E := Moment.separating
  obtain ⟨D',hD'⟩ := hKernelExpansion.out _ t.2.2 f
  exact compact_formula u d (canonicalMeasure u d) π ψ r.genuine hψ V (a.strong r hψ)
    (hNuclearTrace.out _ t.2.1) (hNuclearTrace.out _ t.1)
    (weighted_continuous u d (canonicalMeasure u d) π ψ r.genuine hψ r.strong) f D' hD'

/-- The constant term formula for the actual pair. No assumption on
the character expansion or the cycle enters here. -/
theorem chart_formula (t : TraceInputs r hψ a d D V) :
    (d.parabolic u (fun _ : Unit ↦ inducing u π ψ r.genuine hψ)
      (fun _ ↦ sectionAction Y)).Formula :=
  (d.formula_iff u _ _).mpr (fun _ ↦ chart_trace r hψ a d V t)

end BMSZ.Theory.LeviExtension

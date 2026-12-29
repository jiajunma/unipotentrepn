import CombUnipotent.LeviExtension.ChartVector
import CombUnipotent.Theory.WavefrontGermCanonical
import CombUnipotent.Theory.WavefrontGermSectionTrace
import CombUnipotent.LocalAssumptions

/-! # Separate trace problems for the actual Levi and section actions -/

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
  [PolynormableSpace ℂ H] [FirstCountableTopology H] [T2Space H] [CompleteSpace H]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (H →L[ℂ] H)} {B : Pairing E H}
  {ψ : u.frame.native.large →* ℂ} {Y : Sections U}
  (r : SmoothPair A π σ B) (hψ : u.frame.native.Natural ψ)
  (a : InducedCharts π σ u ψ Y)

variable {i : Cases s xs} {Z : Weak.Diagrams A U R s xs q i}
  (d : TraceTests u)

/-- The Levi action uses the normalized character on the linear block,
including the central sign on the intersection of the two factors. -/
def levi_trace : NuclearModel where
  G := Levi u
  μ := (canonicalMeasure u d).dl
  D := d.source
  π := inducing u π ψ r.genuine hψ

/-- The ambient action is the translation action of the given sections. -/
def section_trace (Y : Sections U) : NuclearModel where
  G := U.G
  μ := U.dg
  D := d.target
  π := sectionAction Y

/-- A kernel problem uses evaluations and scalar matrix coefficients.
It gives no relation between the two character distributions. -/
def chart_kernel (V : VectorSection u ψ π Y) : KernelProblem where
  K := U.native.K
  E := E
  Y := Y.X
  I := d.target.test
  R := compactEval u π ψ V r.genuine hψ (a.strong r hψ)
  W := smoothKernel u d (canonicalMeasure u d) π ψ r.genuine hψ

/-- Register only the single-action trace rules and the common kernel. -/
def TraceInputs (D : LocalData) (V : VectorSection u ψ π Y) : Prop :=
  levi_trace r hψ d ∈ D.nuclearModels ∧
    section_trace d Y ∈ D.nuclearModels ∧
    chart_kernel r hψ a d V ∈ D.kernelProblems

end BMSZ.Theory.LeviExtension

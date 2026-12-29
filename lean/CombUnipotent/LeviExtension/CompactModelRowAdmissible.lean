import CombUnipotent.LeviExtension.CompactModelChartAdmissible
import CombUnipotent.Theory.WavefrontGermActions
import CombUnipotent.Analysis.NativeRallisCharts
import CombUnipotent.Analysis.OpenCellCompactMetaplecticDeterminant

/-! # Compact multiplicities on the chosen descent rows -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.Directional
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms Analysis.RootDensity
open Analysis.OpenCell.Kernel Analysis.Positive MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {AG UG RG : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {Z : Family AG UG RG s xs q} {k : Cases s xs}
  {E H : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
  [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
  [PolynormableSpace ℂ H] [FirstCountableTopology H] [T2Space H] [CompleteSpace H]

open WavefrontRow.Incidence.Germs LeviExtension
variable {π : AG.G →* (E →L[ℂ] E)} {σ : AG.G →* (H →L[ℂ] H)}
    {u : Z.Coordinates k} {ψ : u.frame.native.large →* ℂ} {Y : Sections UG}

omit [FirstCountableTopology E] [CompleteSpace E]
  [FirstCountableTopology H] [T2Space H] [CompleteSpace H] in
set_option maxHeartbeats 800000 in
/-- Admissibility of the given normalized section action follows by
restriction to the embedded smaller compact subgroup. -/
theorem InducedCharts.admissible (w : InducedCharts π σ u ψ Y)
    (h : Column.Admissible AG.native.K (WavefrontRow.Incidence.Germs.action π)) :
    Column.Admissible UG.native.K (sectionAction Y) := by
  have : SeparatingDual ℂ E := Moment.separating
  cases w with
  | charts R _ _ _ _ =>
    exact chart_admissible _ u.frame.embedding
      (fun l ↦ u.frame.core.compact_middle (u.frame.acts l) l.prop)
      R.left R.right R.base h

omit [FirstCountableTopology H] [T2Space H] [CompleteSpace H] in
theorem InducedCharts.admissible_of_types (w : InducedCharts π σ u ψ Y)
    (h : QuotientDual.CountableTypes AG.native.K.subtype π) :
    Column.Admissible UG.native.K (sectionAction Y) := by
  have : SeparatingDual ℂ E := Moment.separating
  exact w.admissible (LeviExtension.admissible_of_types h)

end BMSZ.Theory.GoodIntegral.Directional

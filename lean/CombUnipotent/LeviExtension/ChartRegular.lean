import CombUnipotent.LeviExtension.ChartTrace
import CombUnipotent.Theory.WavefrontColumnTestSystems

/-! # Compact admissibility and one-group character data -/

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


/-- The compact type estimate follows from the given good filtration
of the section action. It uses no associated cycle comparison. -/
theorem section_admissible {U : ClassicalGroup} (Y : Sections U)
    {b : U.CoverData} {F : Moment.Layers U.V Y.X}
    (f : Moment.Layers.Good (U.native.paths b.finite) U.native.K.subtype Y.τ F) :
    Column.Admissible U.native.K (sectionAction Y) := by
  intro S _
  have hc : @CompleteSpace Y.X (IsTopologicalAddGroup.rightUniformSpace _) := by
    rw [IsUniformAddGroup.rightUniformSpace_eq]
    infer_instance
  have : SeparatingDual ℂ Y.X := Moment.separating
  exact Column.coefficients Y.τ hc f.countableTypes S

/-- Topology on the Levi image and the Haar measure induced by
disintegration of the chosen ambient measure. -/
def regular_source : CharacterModel :=
  @CharacterModel.mk (levi_trace r hψ d) (inferInstanceAs (TopologicalSpace (Levi u)))

/-- Topology of the ambient group on the given section chart. -/
def regular_target (Y : Sections U) : CharacterModel :=
  @CharacterModel.mk (section_trace d Y) (inferInstanceAs (TopologicalSpace U.G))

/-- A pair of independent finite rank trace rules and local
integrability statements for the given representations. -/
def RegularInputs (Y : Sections U) : Prop :=
  (regular_source r hψ d).Valid ∧ (regular_target d Y).Valid

end BMSZ.Theory.LeviExtension

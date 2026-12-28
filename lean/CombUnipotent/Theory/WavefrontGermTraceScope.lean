import CombUnipotent.Theory.WavefrontGermRank

/-! # Separate scopes for single-group traces and smoothing kernels -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Analysis.OpenCell Analysis.OpenCell.Frechet Analysis.OpenCell.Induction
open MeasureTheory Filter Topology
open scoped Classical

/-- A single character space, action and measure. -/
structure NuclearModel where
  G : Type
  [group : Group G]
  [measurable : MeasurableSpace G]
  μ : Measure G
  D : CharacterSpace G
  π : Action G

attribute [instance] NuclearModel.group NuclearModel.measurable

def NuclearModel.Valid (P : NuclearModel) : Prop := TraceRule P.μ P.D P.π

/-- The test index, evaluations and scalar pairings of a kernel.
This registration has no fields for traces or cycles. -/
structure KernelProblem where
  K : Type
  E : Type
  Y : Type
  I : Type
  [top : TopologicalSpace K]
  [add : AddCommGroup E]
  [mod : Module ℂ E]
  [fibre : TopologicalSpace E]
  [addY : AddCommGroup Y]
  [modY : Module ℂ Y]
  [sections : TopologicalSpace Y]
  R : Evaluations K E Y
  W : I → K → K → E → (E →L[ℂ] ℂ) → ℂ

attribute [instance] KernelProblem.top KernelProblem.add KernelProblem.mod KernelProblem.fibre
  KernelProblem.addY KernelProblem.modY KernelProblem.sections

def KernelProblem.Expanded (P : KernelProblem) : Prop :=
  ∀ i, ∃ D, Expands P.R D (P.W i)

end BMSZ.Theory.WavefrontRow.Incidence.Germs

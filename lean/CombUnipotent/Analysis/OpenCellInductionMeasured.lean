import CombUnipotent.Analysis.OpenCellInductionMap
import CombUnipotent.Analysis.TensorQuotientSpace

/-! # Measurability of the open orbit integrand on the completed tensor -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open MeasureTheory Frechet Filter Topology

variable {G H Y E F W : Type*} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} {M : Model H Y F W χ ρ}
  [MeasurableSpace G] {μ : Measure G}

variable [TopologicalSpace G] [OpensMeasurableSpace G] [SecondCountableTopology G]
    [TopologicalSpace.PseudoMetrizableSpace W]

/-- Only the elementary section orbits are used to start the integral. -/
def Model.PureContinuous (M : Model H Y F W χ ρ) : Prop :=
  ∀ x y, Continuous fun g ↦ M.δ g (M.elementary x y)

variable [IsUniformAddGroup E] [PolynormableSpace ℂ F]
    [FirstCountableTopology E] [FirstCountableTopology F]

theorem Model.PureContinuous.measurable (h : M.PureContinuous)
    (ι : CompletedTensor E F →L[ℂ] W)
    (he : ∀ x y, ι (pureTensor x y) = M.elementary x y)
    (z : CompletedTensor E F) : StronglyMeasurable fun g ↦ M.δ g (ι z) := by
  have : FirstCountableTopology (CompletedTensor E F) := CompletedTensor.first_countable
  refine CompletedTensor.induct (P := fun x ↦ StronglyMeasurable fun g ↦ M.δ g (ι x)) z
    (IsSeqClosed.isClosed ?_) ?_ ?_
  · intro u a hu hl
    apply stronglyMeasurable_of_tendsto atTop (f := fun i g ↦ M.δ g (ι (u i))) hu
    exact tendsto_pi_nhds.mpr fun g ↦
      ((M.δ g).continuous.comp ι.continuous).continuousAt.tendsto.comp hl
  · intro x y
    simp only [he]
    exact (h x y).stronglyMeasurable
  · intro x y hx hy
    simp only [map_add]
    exact hx.add hy

variable [PolynormableSpace ℂ W] [CompleteSpace W] [T2Space W] [UniformContinuousConstSMul ℂ W]

theorem extension_of_elementary (R : Rapid μ M.δ M.elementary)
    (hc : M.PureContinuous) : Nonempty (Extension μ M) := by
  obtain ⟨ι,he⟩ := R.extension
  refine ⟨⟨ι,he,control_of_pure (hc.measurable ι he) ?_⟩⟩
  intro r hr
  obtain ⟨p,q,hp,hq,h⟩ := R.bound hr
  refine ⟨_,p,q,R.volume,hp,hq,fun g ↦ inv_nonneg.mpr (pow_nonneg (R.pos g).le _),?_⟩
  intro g x y
  rw [ContinuousLinearMap.comp_apply,he]
  exact h g x y

end BMSZ.Analysis.OpenCell.Induction

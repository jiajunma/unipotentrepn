import CombUnipotent.Theory.GoodIntegralSliceBundles
import CombUnipotent.Theory.GoodIntegralVectorSections

/-!
# The two normalized inductions on the smaller group

Use separate complete spaces for the source and its smooth contragredient.
The section data specify the small parabolic, the inducing actions, both
reciprocal characters, the topology of jets and the right translations.
-/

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

/-- On the left the scalar is the restriction of (7.21) with the normalizing
factor for the small parabolic. The other chart uses the reciprocal. -/
inductive InducedCharts (π : AG.G →* (E →L[ℂ] E)) (σ : AG.G →* (H →L[ℂ] H))
    (u : Z.Coordinates k) (ψ : u.frame.native.large →* ℂ) : Sections UG → Prop
  | charts
    {F W V D : Type}
    [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
    [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
    [AddCommGroup V] [Module ℂ V] [UniformSpace V] [IsUniformAddGroup V]
    [AddCommGroup D] [Module ℂ D] [UniformSpace D] [IsUniformAddGroup D]
    {M : Induction.Model UG.G UG.G F W 1 π} {N : Induction.Model UG.G UG.G V D 1 σ}
    {K : Picture M UG.native.K} {L : Picture N UG.native.K}
    [PolynormableSpace ℂ W] [CompleteSpace W] [T2Space W]
    [PolynormableSpace ℂ D] [CompleteSpace D] [T2Space D]
    [PolynormableSpace ℂ F] [FirstCountableTopology F] [T2Space F] [CompleteSpace F]
    [PolynormableSpace ℂ V] [FirstCountableTopology V] [T2Space V] [CompleteSpace V]
    [FirstCountableTopology W] [FirstCountableTopology D]
    {I J₀ I₀ X₀ Y₀ T : Type}
    [TopologicalSpace X₀] [CompactSpace X₀] [TopologicalSpace Y₀] [T2Space Y₀]
    [NormedAddCommGroup T] [NormedSpace ℝ T] {r₀ : J₀ → T → UG.G}
    {V₀ : Type} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀]
    [FiniteDimensional ℝ V₀] [MeasurableSpace V₀] [BorelSpace V₀]
    {pr : UG.G → Y₀} {C C'₁ : Bundle pr I V₀}
    {F₀ : Type} [AddCommGroup F₀] [Module ℂ F₀] [UniformSpace F₀] [IsUniformAddGroup F₀]
    [ContinuousSMul ℂ F₀] [CompleteSpace F₀] [FirstCountableTopology F₀]
    {ds : Measure u.frame.native.W.small} [ds.IsHaarMeasure]
    (R : CompactOpenSections u K ds
      (targetScalar (ψ.comp (smallLift u.frame.native.diagonal))) r₀ C F₀ I₀ X₀)
    (R' : CompactOpenSections u L ds
      (targetScalar (fun x ↦ ((ψ.comp (smallLift u.frame.native.diagonal)) x)⁻¹))
      r₀ C'₁ F₀ I₀ X₀)
    (hpr : Continuous pr)
    (hσ : Schwartz.Full (size (NativeCoordinates.action u.second.e)) R.source.sample)
    (hπ : Schwartz.Full (size (NativeCoordinates.action u.second.e)) R'.source.sample) :
    InducedCharts π σ u ψ (Sections.induced UG M.δ M.target)

end BMSZ.Theory.GoodIntegral.Directional

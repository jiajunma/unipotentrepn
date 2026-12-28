import CombUnipotent.Theory.GoodIntegralJetCompactOpen
import CombUnipotent.Theory.GoodIntegralCompactRead

/-! # Only the two open-cell spaces on the smaller group need be supplied -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

namespace Directional

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity

open Analysis.OpenCell.Induction.Packing Analysis.OpenCell.Kernel
open Analysis.OpenCell Analysis.Positive

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
  rowUniform conjugateUniform rowGroup

variable {A : Stage} {UG RG : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {i : Cases s xs} (Z : Weak.Diagrams A.toClassicalGroup UG RG s xs q i)
  {X : Smooth A}

attribute [local instance] conjugateGroup

/-- Section data entirely on the small side of the open cell. No scalar
action of the doubled group is an argument. -/
inductive SmallSections (X : Smooth A) {k : Cases s xs} (u : Z.family.Coordinates k)
    (ψ : u.frame.native.large →* ℂ) : Sections UG → Prop
  | charts
    {F W V D : Type}
    [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
    [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
    [AddCommGroup V] [Module ℂ V] [UniformSpace V] [IsUniformAddGroup V]
    [AddCommGroup D] [Module ℂ D] [UniformSpace D] [IsUniformAddGroup D]
    {M : Induction.Model UG.G UG.G F W 1 X.π} {N : Induction.Model UG.G UG.G V D 1 (Bar.action X)}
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
    SmallSections X u ψ (Sections.induced UG M.δ M.target)

variable {Z} {k : Cases s xs} {u : Z.family.Coordinates k}
  {ψ : u.frame.native.large →* ℂ} {A₀ : Sections RG} {Y : Sections UG}

set_option maxHeartbeats 2400000 in
theorem SmallSections.geometry (v : SmallSections Z X u ψ Y)
    (hψ : u.frame.native.Natural ψ) (S : ScalarSection u ψ A₀)
    (Γ : Evidence UG) (w : Γ Y.τ) : GeometryWith Z X k u ψ Γ A₀ Y := by
  obtain ⟨B,⟨T⟩⟩ := reciprocal_exists S hψ.continuous
  cases v with
  | charts R R' hpr hσ hπ =>
    exact GeometryWith.schwartz Z (π₀ := A₀.τ) (σ₀ := B.τ) Γ hψ R.jet R'.jet hpr
      (scalarValues S) (scalarValues T)
      (scalarValues_right S) (scalarValues_right T)
      (scalarValues_injective S) (scalarValues_injective T)
      characterValue_on characterValue_on S.full T.full hσ hπ w

end Directional

end BMSZ.Theory.GoodIntegral

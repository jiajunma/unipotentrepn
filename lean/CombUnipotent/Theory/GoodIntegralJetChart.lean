import CombUnipotent.Theory.GoodIntegralJetGeometry

/-! # Both differential-order tests from the actual vector section topology -/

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

local instance conjugateGroup : IsUniformAddGroup (Bar X.E) :=
  isUniformAddGroup_of_addCommGroup

set_option maxHeartbeats 2200000 in
theorem GeometryWith.jet {k : Cases s xs} {u : Z.family.Coordinates k}
    {ψ : u.frame.native.large →* ℂ} (Γ : Evidence UG) (hψ : u.frame.native.Natural ψ)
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

    {F' V' : Type}
    [AddCommGroup F'] [Module ℂ F'] [UniformSpace F'] [IsUniformAddGroup F']
    [PolynormableSpace ℂ F'] [FirstCountableTopology F'] [T2Space F'] [CompleteSpace F']
    [AddCommGroup V'] [Module ℂ V'] [UniformSpace V'] [IsUniformAddGroup V']
    [PolynormableSpace ℂ V'] [FirstCountableTopology V'] [CompleteSpace V']
    {l₁ : F' →L[ℂ] C(RG.native.K,ℂ)} {l₂ : V' →L[ℂ] C(RG.native.K,ℂ)}

    {I J₀ I₀ X₀ Y₀ T : Type}
    [TopologicalSpace X₀] [CompactSpace X₀] [TopologicalSpace Y₀] [T2Space Y₀]
    [NormedAddCommGroup T] [NormedSpace ℝ T] {r₀ : J₀ → T → UG.G}
    {V₀ : Type} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀]
    [FiniteDimensional ℝ V₀] [MeasurableSpace V₀] [BorelSpace V₀]
    {pr : UG.G → Y₀} {C C'₁ : Bundle pr I V₀}
    {F₀ : Type} [AddCommGroup F₀] [Module ℂ F₀] [UniformSpace F₀] [IsUniformAddGroup F₀]
    [ContinuousSMul ℂ F₀] [CompleteSpace F₀] [FirstCountableTopology F₀]

    {π₀ : RG.G →* (F' →L[ℂ] F')} {σ₀ : RG.G →* (V' →L[ℂ] V')}
    {f : F' → UG.G → ℂ} {f' : V' → UG.G → ℂ}
    {ds : Measure u.frame.native.W.small} [ds.IsHaarMeasure]
    (R : JetSections u K ds
      (targetScalar (ψ.comp (smallLift u.frame.native.diagonal))) r₀ C F₀ I₀ X₀)
    (R' : JetSections u L ds
      (targetScalar (fun x ↦ ((ψ.comp (smallLift u.frame.native.diagonal)) x)⁻¹))
      r₀ C'₁ F₀ I₀ X₀)
    (hpr : Continuous pr)
    (L₁ : Values u.frame.native.large RG.native.K.subtype Z.family.ι l₁ f)
    (L₂ : Values u.frame.native.large RG.native.K.subtype Z.family.ι l₂ f')
    (hπ₀ : ∀ g x t, L₁.value (π₀ g x) t = L₁.value x (t*g))
    (hσ₀ : ∀ g x t, L₂.value (σ₀ g x) t = L₂.value x (t*g))
    (hl : Function.Injective L₁.value) (hr' : Function.Injective L₂.value)
    (hc₁' : ∀ t : u.frame.native.large, L₁.scalar t =
      (u.frame.native.char ψ) t)
    (hc₂' : ∀ t : u.frame.native.large, L₂.scalar t =
      (u.frame.native.char (reciprocal ψ)) t)
    (hs₁ : FullScalar l₁ (u.frame.native.large.comap RG.native.K.subtype)
      (Extension.restriction RG.native.K.subtype
        (u.frame.native.char ψ))
      (Extension.smooth {d | Direction d}))
    (hs₂ : FullScalar l₂ (u.frame.native.large.comap RG.native.K.subtype)
      (Extension.restriction RG.native.K.subtype
        (u.frame.native.char (reciprocal ψ)))
      (Extension.smooth {d | Direction d}))
    (hσ : Translations R.source.sample) (hπ : Translations R'.source.sample)
    (w : Γ M.target) :
    GeometryWith Z X k u ψ Γ ⟨F',π₀⟩ (Sections.induced UG M.δ M.target) := by
  obtain ⟨hp,hq⟩ := scalar_bounds u hψ
  obtain ⟨S,hs,h₁⟩ := R.standard hp hσ
  obtain ⟨T',ht,h₂⟩ := R'.standard hq hπ
  exact .chart S T' hpr L₁ L₂ hπ₀ hσ₀ hl hr' hc₁' hc₂' hs₁ hs₂ h₁ h₂
    (by rw [hs]; exact hσ) (by rw [ht]; exact hπ) w

end Directional

end BMSZ.Theory.GoodIntegral

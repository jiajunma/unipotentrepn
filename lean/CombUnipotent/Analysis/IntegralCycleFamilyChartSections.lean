import CombUnipotent.Analysis.IntegralCycleFamilyHeightGrowth
import CombUnipotent.Analysis.IntegralCycleFamilyChartInduced
import CombUnipotent.Analysis.IntegralCycleFamilyChartElementary
import CombUnipotent.Analysis.IntegralCycleFamilyDualRow
import CombUnipotent.Analysis.IntegralCycleFamilyAdjoint

/-! # The principal-series section chart from the parabolic comparison -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests _root_.BMSZ.Analysis.SectionTen.Moment
open MeasureTheory QuotientDual Topology

namespace InductionStep
open BMSZ.Analysis.Positive
open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
namespace ClassicalGroup

open OpenCell OpenCell.Compact OpenCell.Induction
open UniformSpace Cutoff OpenCell.Closure OpenCell.Induction.Packing OpenCell.Kernel
open Diagonal.Forms

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

namespace Family
open Moment.Cycle.Stabilizer.FamilyBounds

variable {A : Stage} {UG RG : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {i : Cases s xs} (Z : Weak.Diagrams A.toClassicalGroup UG RG s xs q i)
  {X : Smooth A}

attribute [local instance] rowUniform conjugateUniform rowGroup

set_option maxHeartbeats 2300000 in
/-- Native normalized sections, the weak second-derivative test on
the scalar factors, and the classical comparison at the two ends.
The comparison is queried only when the preceding marked class has
been read. All four actions come from the indicated section models. -/
inductive ParabolicChart (X : Smooth A) (k : Cases s xs) (u : Z.family.Coordinates k)
    (ψ : u.frame.native.large →* ℂ) : Sections RG → Sections UG → Prop
  | chart {F W V D : Type}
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
    {V₀ Z₁ : Type} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀]
    [FiniteDimensional ℝ V₀] [MeasurableSpace V₀] [BorelSpace V₀]
    {pr : UG.G → Y₀} {C C'₁ : Bundle pr I V₀}
    {F₀ : Type} [AddCommGroup F₀] [Module ℂ F₀] [UniformSpace F₀] [IsUniformAddGroup F₀]
    [ContinuousSMul ℂ F₀] [CompleteSpace F₀] [FirstCountableTopology F₀]

    {π₀ : RG.G →* (F' →L[ℂ] F')} {σ₀ : RG.G →* (V' →L[ℂ] V')}
    {f : F' → UG.G → ℂ} {f' : V' → UG.G → ℂ}
    {ds : Measure u.frame.native.W.small} [ds.IsHaarMeasure]
    (R : GeometricSections K u.frame.native.Y ds
      (targetScalar (ψ.comp (smallLift u.frame.native.diagonal))) r₀ C F₀ I₀ X₀ Z₁)
    (R' : GeometricSections L u.frame.native.Y ds
      (targetScalar (fun x ↦ ((ψ.comp (smallLift u.frame.native.diagonal)) x)⁻¹)) r₀ C'₁ F₀ I₀ X₀ Z₁)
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
    (hT₁ : R.Differential {d | Direction d})
    (hT₂ : R'.Differential {d | Direction d})
    (hσ : WeakOn M.L {d | Direction d}) (hπ : WeakOn N.L {d | Direction d})
    (hτ : WeakOn π₀ {d | Direction d}) (hτ' : WeakOn σ₀ {d | Direction d})
    (w : (assignment (Z.phase k).source (DualPart.momentDescent xs (q.1+q.2))).has
      X.π A.cycle → Weak.RealCycles Z u X.π M.target) :
    ParabolicChart X k u ψ ⟨F',π₀⟩ (Sections.induced UG M.δ M.target)

/-- The chart is indexed by the same Siegel character on both models.
The condition on the character is exactly (7.21). -/
def ParabolicSections (X : Smooth A) (L : Sections RG) (Y : Sections UG) : Prop :=
  ∃ (k : Cases s xs) (u : Z.family.Coordinates k) (ψ : u.frame.native.large →* ℂ),
    u.frame.native.Natural ψ ∧ ParabolicChart Z X k u ψ L Y

set_option maxHeartbeats 2800000 in
/-- The support, genuineness and all regularity conditions in the row
comparison follow before invoking the conclusion of Theorem 10.9. -/
theorem ParabolicSections.row {L : Sections RG} {Y : Sections UG}
    (hsetup : Setup s xs q)
    (ht : A.cycle ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (a : A.toClassicalGroup.CoverData)
    (ha : (assignment a (DualPart.momentDescent xs (q.1+q.2))).has X.π A.cycle)
    (r : Result X) (hg : RadialGrowth.Uniform (RadialGrowth.weight A.native.coord) X.π)
    (z : ParabolicSections Z X L Y) : Z.family.RowSections X L Y := by
  have : CompleteSpace X.E := r.complete
  have : IsUniformAddGroup (Bar X.E) := isUniformAddGroup_of_addCommGroup
  obtain ⟨k,u,ψ,⟨hψ,hpow,hdeck⟩,z⟩ := z
  cases z with
  | chart V₁ V₂ hpr L₁ L₂ hπ₀ hσ₀ hl hr' hc₁' hc₂' hs₁ hs₂
      hT₁ hT₂ hσ hπ hτ hτ' w =>
    let R := TargetSections.mk V₁ (NativeCoordinates.in_matrix u.first hg)
    let R' := TargetSections.mk V₂
      (NativeCoordinates.in_matrix u.first (NativeCoordinates.conjugate hg))
    have := Chart.separated u L₂ hr'
    obtain ⟨b⟩ := r.unitary
    obtain ⟨⟨_,hc⟩,⟨_,hc'⟩⟩ :=
      Chart.controlled u hsetup ht r.genuine (Bar.paired b) Measure.haar ψ hψ hpow hdeck
    have hd := Chart.elementary u R hpr hc X.strong hσ
    have hd' := Chart.elementary u R' hpr hc'
      (fun x ↦ Bar.toBar.continuous.comp (X.strong (Bar.ofBar x))) hπ
    have hs := Chart.induced u R hpr hc hd hσ
    have wave := transfer_of_row Z u r ψ hdeck R.right R.equivariance
      (Weak.adjoint (Z.phase k).source X.strong) (Weak.adjoint (Z.phase i).target hs) hs
      (w ha)
    exact .chart k u ψ hψ R R' hpr L₁ L₂ hpow hdeck hπ₀ hσ₀ hl hr' hc₁' hc₂' hs₁ hs₂
      (Chart.compact u hτ) (Chart.compact u hτ') hd hd' hT₁ hT₂
      (Chart.regular u hσ) (Chart.regular u hπ) (Chart.restrict u hτ)
      (Chart.restrict u hτ').smooth wave

end Family
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen

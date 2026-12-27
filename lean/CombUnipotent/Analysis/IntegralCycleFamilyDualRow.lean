import CombUnipotent.Analysis.IntegralCycleFamilyDualFinite
import CombUnipotent.Analysis.IntegralCycleFamilyDualSobolev
import CombUnipotent.Analysis.IntegralCycleFamilySections

/-! # Native section charts on a preceding unitary row -/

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
  (Fₘ : Family A.toClassicalGroup UG RG s xs q) {X : Smooth A}

local instance rowUniform : UniformSpace X.E := IsTopologicalAddGroup.rightUniformSpace _
local instance conjugateUniform : UniformSpace (Bar X.E) :=
  IsTopologicalAddGroup.rightUniformSpace _
local instance rowGroup : IsUniformAddGroup X.E := isUniformAddGroup_of_addCommGroup

set_option maxHeartbeats 2000000 in
/-- The chart data for the actual pair of principal series. These involve
the row and its conjugate, independently of any choice of invariant form. -/
inductive RowSections (X : Smooth A) : Sections RG → Sections UG → Prop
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
    (k : Cases s xs)
    (u : Fₘ.Coordinates k)
    {ds : Measure u.frame.native.W.small} [ds.IsHaarMeasure]
    (ψ : u.frame.native.large →* ℂ) (hψ : Continuous ψ)
    (R : TargetSections K u.frame.native.Y ds
      (targetScalar (ψ.comp (smallLift u.frame.native.diagonal))) r₀ C F₀ I₀ X₀ Z₁)
    (R' : TargetSections L u.frame.native.Y ds
      (targetScalar (fun x ↦ ((ψ.comp (smallLift u.frame.native.diagonal)) x)⁻¹)) r₀ C'₁ F₀ I₀ X₀ Z₁)
    (hpr : Continuous pr)
    (L₁ : Values u.frame.native.large RG.native.K.subtype Fₘ.ι l₁ f)
    (L₂ : Values u.frame.native.large RG.native.K.subtype Fₘ.ι l₂ f')
    (hpow : u.frame.native.forms.CharacterPower u.frame.native.space
      (u.frame.native.splitCoordinates.middle u.frame.native.space u.frame.native.form)
      u.frame.native.diagonal u.frame.native.paper ψ s)
    (hdeck : s = .B → ∀ t : u.frame.native.large, RG.native.defining.data.rep t.val = 1 → t ≠ 1 → ψ t = -1)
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
    (hL : ∀ x, Continuous fun k ↦ π₀ (RG.native.K.subtype k) x)
    (hR : ∀ y, Continuous fun k ↦ σ₀ (RG.native.K.subtype k) y)
    (hd : ∀ w, Continuous fun g ↦ M.δ g w) (hd' : ∀ w, Continuous fun g ↦ N.δ g w)
    (hT₁ : R.Differential {d | Direction d})
    (hT₂ : R'.Differential {d | Direction d})
    (hσ : Regular UG.native.K.subtype {d | Direction d} M.L)
    (hπ : Regular UG.native.K.subtype {d | Direction d} N.L)
    (hτ : Regular UG.native.K.subtype {d | Direction d} (π₀ ∘ Fₘ.ι))
    (hτ' : ∀ d, Direction d → OpenCell.Closure.Smooth ((σ₀ ∘ Fₘ.ι) ∘ d))
    (wave : RealTransfer u (⇑X.π) (⇑M.target)) :
    RowSections X ⟨F',π₀⟩ (Sections.induced UG M.δ M.target)

set_option maxHeartbeats 1600000 in
theorem native_of_row {L : Sections RG} {Y : Sections UG}
    {xs₀ : DualPart} {t : MarkedCycle} {a : A.toClassicalGroup.CoverData}
    (r : Result X) (ha : (assignment a xs₀).has X.π t)
    (b : Witness X) (htop : Bar.Sobolev b) (hexp : Bar.Exponentials A)
    (z : Fₘ.RowSections X L Y) :
    Fₘ.NativeSections.{0,0,0,0,0,0,0,0} X.π (Bar.action X) (Bar.pair b) L Y := by
  cases z with
  | chart k u ψ hψ R R' hpr L₁ L₂ hpow hdeck hπ₀ hσ₀ hl hr' hc₁' hc₂' hs₁ hs₂
      hL hR hd hd' hT₁ hT₂ hσ hπ hτ hτ' wave =>
    exact .chart (j := Bar.inclusion b) (v := Bar.conjugate b)
      (P₁ := {d | Direction d}) k u ψ hψ R R' hpr L₁ L₂ hpow hdeck hπ₀ hσ₀ hl hr'
      hc₁' hc₂' hs₁ hs₂ hL hR hd hd' (Bar.admissible r ha) (Bar.hilbert b)
      (Bar.injective b) (Bar.conjugate_injective b) (Bar.dense b) (Bar.conjugate_dense b)
      (fun l ↦ Bar.isometry b (A.native.K.subtype l))
      (Bar.source b htop) (Bar.opposite b htop) (Bar.weak_on X hexp)
      (Bar.opposite_weak (X := X) hexp) hT₁ hT₂ (fun _ hd ↦ hd) hσ hπ hτ hτ' wave

end Family
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen

import CombUnipotent.Analysis.IntegralCycleFamilyWavefront
import CombUnipotent.Analysis.OpenCellCompactTenStatement
import CombUnipotent.Analysis.OpenCellCompactTenFiltered

/-! # Explicit native coordinates for the two induced section spaces -/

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
variable {AG UG RG : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {β : ℝ} {t : MarkedCycle} (Fₘ : Family AG UG RG s xs q)

open scoped InnerProductSpace

variable {E U : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup U] [Module ℂ U] [UniformSpace U] [PolynormableSpace ℂ U]
  [IsUniformAddGroup E] [CompleteSpace E] [T2Space E] [FirstCountableTopology E]
  [IsUniformAddGroup U] [CompleteSpace U] [T2Space U] [FirstCountableTopology U]
  {ρ : AG.G →* (E →L[ℂ] E)} {σ : AG.G → U →L[ℂ] U} {B : Pairing E U}

set_option maxHeartbeats 2000000 in
/-- Actual coordinates for the two principal series. Only smooth section
data, the character conditions (7.21), the chosen Hilbert pair and the
classical wavefront statements are supplied. The star presentation and
the diagram value of the induced cycle are derived below. -/
inductive NativeSections (ρ : AG.G →* (E →L[ℂ] E)) (σ : AG.G → U →L[ℂ] U)
    (B : Pairing E U) : Sections RG → Sections UG → Prop
  | chart {F W V D : Type}
    [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
    [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
    [AddCommGroup V] [Module ℂ V] [UniformSpace V] [IsUniformAddGroup V]
    [AddCommGroup D] [Module ℂ D] [UniformSpace D] [IsUniformAddGroup D]
    {M : Induction.Model UG.G UG.G F W 1 ρ} {N : Induction.Model UG.G UG.G V D 1 σ}
    {K : Picture M UG.native.K} {L : Picture N UG.native.K}
    [PolynormableSpace ℂ W] [CompleteSpace W] [T2Space W]
    [PolynormableSpace ℂ D] [CompleteSpace D] [T2Space D]

    {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    {j : E →L[ℂ] Q} {v : U →L⋆[ℂ] Q}
    [PolynormableSpace ℂ F] [FirstCountableTopology F] [T2Space F] [CompleteSpace F]
    [PolynormableSpace ℂ V] [FirstCountableTopology V] [T2Space V] [CompleteSpace V]
    [FirstCountableTopology W] [FirstCountableTopology D]

    {F' V' : Type}
    [AddCommGroup F'] [Module ℂ F'] [UniformSpace F'] [IsUniformAddGroup F']
    [PolynormableSpace ℂ F'] [FirstCountableTopology F'] [T2Space F'] [CompleteSpace F']
    [AddCommGroup V'] [Module ℂ V'] [UniformSpace V'] [IsUniformAddGroup V']
    [PolynormableSpace ℂ V'] [FirstCountableTopology V'] [CompleteSpace V']
    {l₁ : F' →L[ℂ] C(RG.native.K,ℂ)} {l₂ : V' →L[ℂ] C(RG.native.K,ℂ)}

    {P₁ : Set (ℝ → AG.native.K)}
    {I J₀ I₀ X₀ Y₀ T : Type*}
    [TopologicalSpace X₀] [CompactSpace X₀] [TopologicalSpace Y₀] [T2Space Y₀]
    [NormedAddCommGroup T] [NormedSpace ℝ T] {r₀ : J₀ → T → UG.G}
    {V₀ Z₁ : Type} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀]
    [FiniteDimensional ℝ V₀] [MeasurableSpace V₀] [BorelSpace V₀]
    {pr : UG.G → Y₀} {C C'₁ : Bundle pr I V₀}
    {F₀ : Type*} [AddCommGroup F₀] [Module ℂ F₀] [UniformSpace F₀] [IsUniformAddGroup F₀]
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
    (hU : Admissible AG.dk AG.native.K.subtype σ)
    (hB : ∀ x y, B x y = ⟪v y,j x⟫_ℂ)
    (hj : Function.Injective j) (hv : Function.Injective v)
    (hdj : DenseRange j) (hdv : DenseRange v)
    (hj' : ∀ l x, ‖j (ρ (AG.native.K.subtype l) x)‖ = ‖j x‖)
    (hA : SmoothTopology (ρ ∘ AG.native.K.subtype) P₁ (normA j))
    (hD : SmoothTopology (σ ∘ AG.native.K.subtype) P₁ (normD v))
    (hw : WeakOn ρ {d | Direction d}) (hw' : WeakOn σ {d | Direction d})
    (hT₁ : R.Differential {d | Direction d})
    (hT₂ : R'.Differential {d | Direction d})
    (hP : ∀ d ∈ P₁, Direction d)
    (hσ : Regular UG.native.K.subtype {d | Direction d} M.L)
    (hπ : Regular UG.native.K.subtype {d | Direction d} N.L)
    (hτ : Regular UG.native.K.subtype {d | Direction d} (π₀ ∘ Fₘ.ι))
    (hτ' : ∀ d, Direction d → OpenCell.Closure.Smooth ((σ₀ ∘ Fₘ.ι) ∘ d))
    (wave : RealTransfer u (⇑ρ) (⇑M.target)) :
    NativeSections ρ σ B ⟨F',π₀⟩ (Sections.induced UG M.δ M.target)

set_option maxHeartbeats 4000000 in
theorem from_sections {L : Sections RG} {Y : Sections UG}
    (hsetup : Setup s xs q)
    (ht : t ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (d : AG.CoverData)
    (ha : (assignment d (DualPart.momentDescent xs (q.1+q.2))).has ρ t)
    (hgen : InductionStep.Genuine AG.native.defining ρ)
    (hp : QuotientDual.Paired (⇑ρ) σ B)
    (h : QuotientDual.Bounded AG.native.geometry AG.sig.kind.mult β AG.native.profile ρ B)
    (hβ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < β)
    (z : Fₘ.NativeSections ρ σ B L Y) : Fₘ.SectionInduction ρ B t L Y := by
  have hinv (g : AG.G) (x : E) (y : U) : B (ρ g x) (σ g y) = B x y := by
    rw [hp.adjoint]
    change B ((ρ g⁻¹ * ρ g) x) y = _
    rw [← map_mul,inv_mul_cancel,map_one]
    rfl
  cases z with
  | chart k u ψ hψ R R' hpr L₁ L₂ hpow hdeck hπ₀ hσ₀ hl hr' hc₁' hc₂' hs₁ hs₂
      hL hR hd hd' hU hB hj hv hdj hdv hj' hA hD hw hw' hT₁ hT₂ hP hσ hπ hτ hτ' wave =>
    exact Fₘ.native_7_5 k hsetup ht u ψ hψ R R' hpr L₁ L₂ hpow hgen hdeck
      hπ₀ hσ₀ hl hr' hc₁' hc₂' hs₁ hs₂ hL hR hd hd' hinv hU hB hj hv hdj hdv hj' hA hD
      hw hw' hT₁ hT₂ hP hσ hπ hτ hτ' ha.1 h hβ (from_actual u hsetup ht ha wave)

end Family
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen

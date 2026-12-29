import CombUnipotent.Analysis.NativeRallisCellSiegel
import CombUnipotent.Analysis.NativeRallisBlockOrbit

/-! # The two extensions and the unfolded forms on a specified block system -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.Directional.OnBlocks
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.BlockRow Diagonal.Forms Analysis.RootDensity
open Analysis.OpenCell.Kernel Analysis.Positive MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv BlockPlane.locally_small BlockPlane.locally_large

variable {AG UG RG : ClassicalGroup} {s : Kind}
  {Z : BlockRow AG UG RG s}
  {E H : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
  [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
  [PolynormableSpace ℂ H] [FirstCountableTopology H] [T2Space H] [CompleteSpace H]

open Symplectic QuotientDual StarExact StarExact.IntegralTests
variable {u : Z.Coordinates} {ψ : u.frame.native.large →* ℂ}
  {L L' : Sections RG} {Y : Sections UG}
namespace SiegelCharacter

variable {ν : ℝ} (c : SiegelCharacter u ψ ν)
  {π : AG.G →* (E →L[ℂ] E)} {σ : AG.G →* (H →L[ℂ] H)} {B : Pairing E H}
  (r : SmoothPair AG π σ B)
  {μ : ℝ} {κ : ℕ} (hm : NativePlane.maximal RG)
  (hdim : UG.sig.dim = AG.sig.dim + 2*κ)
  (hb : Bounded AG.native.geometry AG.sig.kind.mult μ AG.native.profile π B)
  (hμ : 2*|ν| - κ - AG.sig.kind.mult < μ)

variable {F W V D : Type}
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  [AddCommGroup V] [Module ℂ V] [UniformSpace V] [IsUniformAddGroup V]
  [AddCommGroup D] [Module ℂ D] [UniformSpace D] [IsUniformAddGroup D]
  {M : Induction.Model UG.G UG.G F W c.diagonal.val π}
  {N : Induction.Model UG.G UG.G V D c.diagonal.val σ}
  {K : Picture M UG.native.K} {K' : Picture N UG.native.K}
  [PolynormableSpace ℂ W] [CompleteSpace W] [T2Space W]
  [PolynormableSpace ℂ D] [CompleteSpace D] [T2Space D]
  [PolynormableSpace ℂ F] [FirstCountableTopology F] [T2Space F] [CompleteSpace F]
  [PolynormableSpace ℂ V] [FirstCountableTopology V] [T2Space V] [CompleteSpace V]
  [FirstCountableTopology W] [FirstCountableTopology D]
  {I J₀ I₀ X₀ Y₀ T₀ : Type}
  [TopologicalSpace X₀] [CompactSpace X₀] [TopologicalSpace Y₀] [T2Space Y₀]
  [NormedAddCommGroup T₀] [NormedSpace ℝ T₀] {r₀ : J₀ → T₀ → UG.G}
  {V₀ : Type} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀]
  [FiniteDimensional ℝ V₀] [MeasurableSpace V₀] [BorelSpace V₀]
  {pr : UG.G → Y₀} {C C' : Bundle pr I V₀}
  {F₀ : Type} [AddCommGroup F₀] [Module ℂ F₀] [UniformSpace F₀] [IsUniformAddGroup F₀]
  [ContinuousSMul ℂ F₀] [CompleteSpace F₀] [FirstCountableTopology F₀]
  {ds : Measure u.frame.native.W.small} [ds.IsHaarMeasure]

open Cutoff
include r hm hdim hb hμ in
set_option maxHeartbeats 5200000 in
theorem cell_forms
    (S : ScalarSection u ψ L) (T : ScalarSection u (reciprocal ψ) L')
    (R : TargetSections K u.frame.native.Y ds
      (targetScalar (ψ.comp (smallLift u.frame.native.diagonal))) r₀ C F₀ I₀ X₀ Unit)
    (R' : TargetSections K' u.frame.native.Y ds
      (targetScalar (fun x ↦ ((ψ.comp (smallLift u.frame.native.diagonal)) x)⁻¹))
      r₀ C' F₀ I₀ X₀ Unit)
    (hpr : Continuous pr)
    (hT₁ : R.Differential {d | Direction d})
    (hT₂ : R'.Differential {d | Direction d})
    (wk : WeakOn M.L {d | Direction d}) (wk' : WeakOn N.L {d | Direction d}) :
    ∃ (a : F →L[ℂ] L.X) (b : V →L[ℂ] L'.X),
      (∀ x z, (scalarValues S).value (a x) z = Extension.extendsByZero Z.ι
        (u.frame.native.char ψ) (M.value x) z) ∧
      (∀ y z, (scalarValues T).value (b y) z = Extension.extendsByZero Z.ι
        (u.frame.native.char (reciprocal ψ)) (N.value y) z) ∧
      (∀ x h, atGroup S (Z.ι h) (a x) = M.value x h) ∧
      (∀ y h, atGroup T (Z.ι h) (b y) = N.value y h) ∧
      (∀ h x, a (M.L h x) = L.τ (Z.ι h) (a x)) ∧
      (∀ h v, b (N.L h v) = L'.τ (Z.ι h) (b v)) ∧
      Nonempty (OrbitForms AG.dg (coefficients π B)
        (u.frame.native.view c.continuous (scalarValues S) characterValue_on
          (scalarValues_right S) T.compact) a b M N) := by
  let p := u.frame.native
  let a := p.splitCoordinates
  let m := u.frame.embedding
  let dp : Measure p.large := Measure.haar
  have hM := p.diagonal
  have hY := a.stabilizers p.hflag
  have hor := a.isometry p.space p.form
  have hj := a.middle p.space p.form
  have hη : Continuous p.W.small.subtype := continuous_subtypeVal
  let : SecondCountableTopology p.W.small :=
    inferInstanceAs (SecondCountableTopology (p.W.small : Set UG.G))
  obtain ⟨hcont,hₘ,hι⟩ := a.continuous p.space hj hM p.form hY
  have C₁ := a.frame p.space hM p.form hY p.size p.central
  have ch := a.chart p.space hM p.form
  have hP : ∀ d ∈ {d : ℝ → AG.native.K | Direction d}, Direction d := fun _ h ↦ h
  have g := MatrixAdjoint.conjugation hι hP (a.compact_coordinates p.space hM p.form)
  have hT₁' : R.Differential (SplitCoordinates.directions (A := AG) (U := UG) m p.W.small.subtype) := by
    intro i
    obtain ⟨n,h⟩ := hT₁ i
    exact ⟨n,a.operators p.space hM p.form hY p.size p.central (ρ := M.L)
      (Chart.regular u wk) h⟩
  have hT₂' : R'.Differential (SplitCoordinates.directions (A := AG) (U := UG) m p.W.small.subtype) := by
    intro i
    obtain ⟨n,h⟩ := hT₂ i
    exact ⟨n,a.operators p.space hM p.form hY p.size p.central (ρ := N.L)
      (Chart.regular u wk') h⟩
  let W₁ := p.view c.continuous (scalarValues S) characterValue_on (scalarValues_right S) T.compact
  have hmove (g : AG.G) (z : RG.native.K) :
      RG.native.K.subtype z * Z.j g * (RG.native.K.subtype ((W₁.action g).move z))⁻¹ ∈ p.large :=
    p.shift.relation (Z.j g) z
  have hw₀ (g : AG.G) (z : RG.native.K) : W₁.ρ g z =
      (scalarValues S).scalar
        (RG.native.K.subtype z * Z.j g * (RG.native.K.subtype ((W₁.action g).move z))⁻¹) :=
    (characterValue_on (ψ := ψ) (p.shift.factor (Z.j g) z)).symm
  have hg := Z.overlap u.C₀ hM π ψ r.genuine
    (fun e t h₀ ↦ c.genuine e t ((u.C₃.kernel _).mp h₀))
  obtain ⟨⟨_,hc⟩,⟨_,hc'⟩⟩ := c.controlled r ds
  have hd := Chart.elementary_character u R hpr hc c.diagonal.cont r.strong wk
  have hd' := Chart.elementary_character u R' hpr hc' c.diagonal.cont r.dualStrong wk'
  obtain ⟨hτ,hτ'⟩ := c.derivatives S T
  have hdef := Z.d.defining u.C₀ u.C₃ (Z.phase)
  have hker := u.C₂.finite Z.phase.target
  exact siegel_forms (W₁ := W₁) (A := Symplectic.coefficients π B) (π₀ := L.τ) (σ₀ := L'.τ)
      (χ := c.diagonal.val) (j := r.j) (v := r.v) (ψ.comp (smallLift hM))
      R R' hY hdef hker hη p.small_ker hₘ
      continuous_subtypeVal hpr continuous_subtypeVal dp RG.dg UG.dg p.central hM
      continuous_subtypeVal hcont Z.cont p.forms p.space p.form p.size hor hj
      a.image u.C₃.cont (a.components p.space p.form) (scalarValues S) (scalarValues T)
      p.paper ψ c.continuous c.exponent rfl rfl (fun _ _ ↦ rfl) p.radical hg (fun _ ↦ rfl)
      (scalarValues_right S) (scalarValues_right T) (scalarValues_injective S)
      (scalarValues_injective T) characterValue_on characterValue_on S.full T.full
      (Chart.compact u hτ) (Chart.compact u hτ') hmove hw₀ hd hd'
      (fun g l x ↦ by rw [map_mul]; rfl) r.invariant (fun _ _ _ ↦ rfl) hι r.admissible
      r.form r.injective r.dualInjective r.dense r.dualDense
      (fun x ↦ by rw [map_one]; rfl) (fun y ↦ by rw [map_one]; rfl)
      r.isometry (dual_norm r.form r.dense r.invariant r.isometry)
      r.smooth r.dualSmooth C₁ (fun _ h ↦ h.1) r.weak r.dualWeak hT₁' hT₂'
      hP g ch (fun _ h ↦ h) (Chart.regular u wk) (Chart.regular u wk')
      UG.native.separates (Chart.restrict u hτ) (Chart.restrict u hτ').smooth r.strong
      (c.growthInput hm hdim S T) AG.native.geometry hb hμ

end SiegelCharacter
end BMSZ.Theory.GoodIntegral.Directional.OnBlocks

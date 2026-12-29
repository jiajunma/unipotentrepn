import CombUnipotent.Analysis.NativeRallisCellPrincipal

/-! # Extension by zero and the scalar representatives of both tests -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal
open Closure Induction Induction.Packing Kernel

variable {G H X E F W U V D : Type*} [Group G] [Group H]
  [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology G] [CompactSpace X]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  [AddCommGroup U] [Module ℂ U] [UniformSpace U] [PolynormableSpace ℂ U]
  [AddCommGroup V] [Module ℂ V] [UniformSpace V] [IsUniformAddGroup V]
  [AddCommGroup D] [Module ℂ D] [UniformSpace D] [IsUniformAddGroup D]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} {σ : G → U →L[ℂ] U}
  {M : Induction.Model H H F W χ ρ} {N : Induction.Model H H V D χ σ}
  {μ : Measure G} {ν : Measure X} {B : Pairing E U}
  {A : G → Pairing E U}
  {K : Picture M X} {L : Picture N X}

variable [IsUniformAddGroup E] [CompleteSpace E] [T2Space E]
  [IsUniformAddGroup U] [CompleteSpace U] [T2Space U]
  [PolynormableSpace ℂ W] [CompleteSpace W] [T2Space W]
  [PolynormableSpace ℂ D] [CompleteSpace D] [T2Space D]
  [IsFiniteMeasure ν] [SigmaFinite μ]
  [μ.IsMulLeftInvariant] [μ.IsInvInvariant]

variable {Q : Type*} [Group X] [IsTopologicalGroup X] [SecondCountableTopology X]
  [ν.IsOpenPosMeasure] [ν.IsMulRightInvariant] [ν.IsMulLeftInvariant] [ν.IsInvInvariant]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  {i : X →* H} {j : E →L[ℂ] Q} {v : U →L⋆[ℂ] Q}
  {P : Set (ℝ → X)} {Z : Set (ℝ → H)}
  [PolynormableSpace ℂ F] [FirstCountableTopology F] [T2Space F] [CompleteSpace F]
  [PolynormableSpace ℂ V] [FirstCountableTopology V] [T2Space V] [CompleteSpace V]
  [FirstCountableTopology W] [FirstCountableTopology D]

variable {F' V' : Type*}
  [AddCommGroup F'] [Module ℂ F'] [UniformSpace F'] [IsUniformAddGroup F']
  [PolynormableSpace ℂ F'] [FirstCountableTopology F'] [CompleteSpace F']
  [AddCommGroup V'] [Module ℂ V'] [UniformSpace V'] [IsUniformAddGroup V']
  [PolynormableSpace ℂ V'] [FirstCountableTopology V'] [CompleteSpace V']
  [FirstCountableTopology E]
  {S' : G → Pairing F' V'}

variable {K₁ : Type*} [TopologicalSpace K₁] [CompactSpace K₁] [MeasurableSpace K₁]
  [BorelSpace K₁] {dk₁ : Measure K₁} {W₁ : View dk₁ S'}
variable {L₁ : Type*} [Group L₁] [TopologicalSpace L₁] [MeasurableSpace L₁]
  [OpensMeasurableSpace L₁] [CompactSpace L₁] {dl : Measure L₁}
  [IsFiniteMeasure dl] [dl.IsOpenPosMeasure]
  {ι : L₁ →* X} {i₁ : L₁ →* G} {P₁ : Set (ℝ → L₁)}

local instance : IsUniformAddGroup (fixed M.δ) := .comap (fixed M.δ).toAddSubgroup.subtype
local instance : IsUniformAddGroup (fixed N.δ) := .comap (fixed N.δ).toAddSubgroup.subtype
open scoped InnerProductSpace

variable [T2Space G] [IsTopologicalGroup G] [FirstCountableTopology U]
  [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]
  [TopologicalSpace H] [T2Space H] [IsTopologicalGroup H]
  {S₀ : Type*} [Group S₀] [TopologicalSpace S₀] [IsTopologicalGroup S₀]
  [WeaklyLocallyCompactSpace S₀] [SigmaCompactSpace S₀]
  [MeasurableSpace S₀] [MeasurableMul S₀] [OpensMeasurableSpace S₀]
  {ds : Measure S₀} [ds.IsMulLeftInvariant] [ds.IsOpenPosMeasure]
  [IsFiniteMeasureOnCompacts ds] [SFinite ds]
  {η : S₀ →* H} {m : G →* H} {θ θ' : S₀ → ℂ}
  {U₀ D₀ Z₀ : Type*}
  [NormedAddCommGroup U₀] [InnerProductSpace ℝ U₀] [FiniteDimensional ℝ U₀]
  [NormedAddCommGroup D₀] [InnerProductSpace ℝ D₀] [FiniteDimensional ℝ D₀]
  [NormedAddCommGroup Z₀] [InnerProductSpace ℝ Z₀] [FiniteDimensional ℝ Z₀]
  {A₀ : G →* (U₀ →L[ℝ] U₀)} {B₀ : H →* (D₀ →L[ℝ] D₀)}
  {Q₀ : Gram.Parabolic m η i} {Y : Gram.Witt Q₀ A₀ B₀ Z₀}
  {I J₀ I₀ X₀ Y₀ T : Type*}
  [TopologicalSpace X₀] [CompactSpace X₀] [TopologicalSpace Y₀] [T2Space Y₀]
  [NormedAddCommGroup T] [NormedSpace ℝ T] {r₀ : J₀ → T → H}
  {V₀ Z₁ : Type} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀]
  [FiniteDimensional ℝ V₀] [MeasurableSpace V₀] [BorelSpace V₀]
  {pr : H → Y₀} {C C'₁ : Bundle pr I V₀}
  {F₀ : Type*} [AddCommGroup F₀] [Module ℂ F₀] [UniformSpace F₀] [IsUniformAddGroup F₀]
  [ContinuousSMul ℂ F₀] [CompleteSpace F₀] [FirstCountableTopology F₀]

variable [IsFiniteMeasure dk₁] [dk₁.IsOpenPosMeasure]

open RootDensity
variable {s₁ s₂ o : Signature} {κ₀ : ℕ} {ν₀ β : ℝ} {α : Type*}

variable {J : Type*} [Group J] [Group K₁] [IsTopologicalGroup K₁]
  [SecondCountableTopology K₁] [dk₁.IsMulRightInvariant]
  {π₀ : J →* (F' →L[ℂ] F')} {σ₀ : J →* (V' →L[ℂ] V')}
  {i₀ : K₁ →* J} {m₁ : G →* J} {m₂ : H →* J}
variable [TopologicalSpace J] [IsTopologicalGroup J] [T2Space K₁] [dk₁.IsMulLeftInvariant]
  {P₀ : Subgroup J}
  {T₁ : J →* ((U₀ × D₀) →L[ℝ] (U₀ × D₀))} {I₁ : Type*}
  {f : F' → H → ℂ} {f' : V' → H → ℂ}
variable [SecondCountableTopology H] [T2Space J] [LocallyCompactSpace J]
  [SecondCountableTopology J] {Z₂ : Set (ℝ → K₁)} {c₁ c₂ : P₀ →* ℂ}
  [MeasurableSpace J] [BorelSpace J]

set_option maxHeartbeats 6000000 in
theorem extended_forms
    (R : MatrixData K Y ds θ r₀ C F₀ I₀ X₀ Z₁)
    (R' : MatrixData L Y ds θ' r₀ C'₁ F₀ I₀ X₀ Z₁)
    (hY : Stabilizers Y i₁ ι)
    (hA₀ : IsProperMap (graph A₀)) (hB₀ : IsProperMap (graph B₀))
    (hη : Continuous η) (hf : IsCompact (η.ker : Set S₀))
    (hm : Continuous m) (hi : Continuous i) (hpr : Continuous pr)
    (hK₀ : Continuous i₀) (hdec : ∀ x : J, ∃ t : P₀, ∃ k, x = t * i₀ k)
    (dp : Measure P₀) [dp.IsHaarMeasure]
    (hmod : ∀ a : P₀, ∀ F : P₀ → ℝ≥0∞, Measurable F →
      (∫⁻ b, F (b*a) ∂dp) = (‖c₁ a * c₂ a‖₊ : ℝ≥0∞) * ∫⁻ b, F b ∂dp)
    (dj : Measure J) [dj.IsHaarMeasure] [dj.IsMulRightInvariant]
    (hker : ∀ g, (∀ u, A₀ g u = u) → ∃ s, m g = η s)
    (hM : Diagonal Y P₀ T₁ m₁ m₂)
    (h₀ : Continuous i₁) (hc₁ : Continuous m₁) (hc₂ : Continuous m₂)
    (D₁ : Diagonal.Forms Y T₁ I₁) (W₀ : Hyperbolic.Space D₁.b)
    (hd₀ : ∀ x y, D₁.d x y = W₀.form x y)
    (hsize : Module.finrank ℝ D₀ = Module.finrank ℝ U₀ + 2 * Module.finrank ℝ Z₀)
    (hfull : D₁.Full)
    (hT : Continuous T₁) (hK : Diagonal.Components i₀ T₁)
    (L₁ : Values P₀ i₀ m₂ W₁.left f) (L₂ : Values P₀ i₀ m₂ W₁.dual f')
    (hphase : ∀ t, c₁ t * c₂ t = (‖c₁ t * c₂ t‖ : ℂ))
    (hθ₁ : ∀ s, L₁.scalar (m₂ (η s)) = θ s) (hθ₂ : ∀ s, L₂.scalar (m₂ (η s)) = θ' s)
    (hχ₁ : ∀ g, L₁.scalar (m₁ g * m₂ (m g)) = χ g)
    (hχ₂ : ∀ g, L₂.scalar (m₁ g * m₂ (m g)) = χ g)
    (hπ₀ : ∀ g x t, L₁.value (π₀ g x) t = L₁.value x (t*g))
    (hσ₀ : ∀ g x t, L₂.value (σ₀ g x) t = L₂.value x (t*g))
    (hl : Function.Injective L₁.value) (hr' : Function.Injective L₂.value)
    (hc₁' : ∀ t : P₀, L₁.scalar t = c₁ t) (hc₂' : ∀ t : P₀, L₂.scalar t = c₂ t)
    (hcont₁ : Continuous c₁) (hcont₂ : Continuous c₂)
    {d₁ d₂ : ℝ}
    (hm₁ : ∀ t : P₀, ‖c₁ t‖ = |(planeEnd Y T₁ t).det| ^ d₁)
    (hm₂ : ∀ t : P₀, ‖c₂ t‖ = |(planeEnd Y T₁ t).det| ^ d₂)
    {N₁ N₂ : Type*} [NormedAddCommGroup N₁] [NormedSpace ℝ N₁] [CompleteSpace N₁]
    [NormedAddCommGroup N₂] [NormedSpace ℝ N₂] [CompleteSpace N₂]
    {u : N₁ → H} (hprod : Extension.Product Z u) (hchart : Extension.MatrixFrame B₀ u)
    (hkd₀ : ∀ d ∈ Z, ContDiff ℝ ∞ (B₀ ∘ d))
    (ht : Extension.Transverse m₂ P₀ T₁ B₀ N₂)
    (hdc₁ : DifferentiableAt ℝ (c₁ ∘ ht.left) 0)
    (hdc₂ : DifferentiableAt ℝ (c₂ ∘ ht.left) 0)
    (hdir : ∀ d ∈ Z₂, Direction d)
    (hkd : ∀ d ∈ Z₂, ContDiff ℝ ∞ (fun t ↦ T₁ (i₀ (d t))))
    (hs₁ : FullScalar W₁.left (P₀.comap i₀) (Extension.restriction i₀ c₁) (Extension.smooth Z₂))
    (hs₂ : FullScalar W₁.dual (P₀.comap i₀) (Extension.restriction i₀ c₂) (Extension.smooth Z₂))
    (hL : ∀ x, Continuous fun k ↦ π₀ (i₀ k) x)
    (hR : ∀ y, Continuous fun k ↦ σ₀ (i₀ k) y)
    (hmove : ∀ g k, i₀ k * m₁ g * (i₀ ((W₁.action g).move k))⁻¹ ∈ P₀)
    (hw₀ : ∀ g k, W₁.ρ g k = L₁.scalar (i₀ k * m₁ g * (i₀ ((W₁.action g).move k))⁻¹))
    (hd : M.PureContinuous) (hd' : N.PureContinuous)
    (hρ : ∀ g h x, ρ (g*h) x = ρ g (ρ h x))
    (hinv : ∀ g x y, B (ρ g x) (σ g y) = B x y)
    (hA' : ∀ g x y, A g x y = B (ρ g x) y)
    (hι : Continuous ι) (hc : Continuous (fun k ↦ χ (i₁ k)⁻¹))
    (hU : Admissible dl i₁ σ)
    (hB : ∀ x y, B x y = ⟪v y,j x⟫_ℂ)
    (hj : Function.Injective j) (hv : Function.Injective v)
    (hdj : DenseRange j) (hdv : DenseRange v)
    (h₁ : ∀ x, ρ 1 x = x) (h₂ : ∀ y, σ 1 y = y)
    (hj' : ∀ l x, ‖j (ρ (i₁ l) x)‖ = ‖j x‖)
    (hv' : ∀ l y, ‖v (σ (i₁ l) y)‖ = ‖v y‖)
    (hA : SmoothTopology (ρ ∘ i₁) P₁ (normA j))
    (hD : SmoothTopology (σ ∘ i₁) P₁ (normD v))
    {Y₁ : Set (ℝ → H)} {Y₂ : Set (ℝ → G)}
    (C₁ : Frame m η i P Y₁ Y₂) (hY₁ : Y₁ ⊆ Z)
    (hw : WeakOn ρ Y₂) (hw' : WeakOn σ Y₂)
    (hT₁ : R.Differential Y₁) (hT₂ : R'.Differential Y₁)
    (hP : ∀ d ∈ P₁, Direction d) (g : Conjugation ι P₁ P) (ch : Chart ν P)
    (hp : ∀ p ∈ P, (i ∘ p) ∈ Z) (hn : ∀ p ∈ P, (fun t ↦ (i (p t))⁻¹) ∈ Z)
    (hσ : Regular i Z M.L) (hπ : Regular i Z N.L)
    (hs : (Kernels.algebra (K := X)).SeparatesPoints)
    (hτ : Regular i Z (π₀ ∘ m₂)) (hτ' : ∀ d ∈ Z, Smooth ((σ₀ ∘ m₂) ∘ d))
    (hr : ∀ x, Continuous fun g ↦ ρ g x)
    (Λ : GrowthInput μ dk₁ W₁ s₁ s₂ o κ₀ ν₀)
    (d : RadialPolynomial.Geometry Λ.T.coord α)
    (h : QuotientDual.Bounded d s₁.kind.mult β Λ.Ξ ρ B)
    (hβ : 2*|ν₀| - κ₀ - s₁.kind.mult < β) :
    ∃ (a : F →L[ℂ] F') (b : V →L[ℂ] V'),
      (∀ x z, L₁.value (a x) z = Extension.extendsByZero m₂ c₁ (M.value x) z) ∧
      (∀ y z, L₂.value (b y) z = Extension.extendsByZero m₂ c₂ (N.value y) z) ∧
      (∀ x h, f (a x) h = M.value x h) ∧ (∀ y h, f' (b y) h = N.value y h) ∧
      (∀ h x, a (M.L h x) = π₀ (m₂ h) (a x)) ∧
      (∀ h v, b (N.L h v) = σ₀ (m₂ h) (b v)) ∧
      Nonempty (OrbitForms μ A W₁ a b M N) := by
  have hclosed := hM.closed hT
  have : T2Space (J ⧸ P₀) := Iwasawa.hausdorff hclosed
  let : MeasurableSpace (J ⧸ P₀) := borel _
  have : BorelSpace (J ⧸ P₀) := ⟨rfl⟩
  obtain ⟨δ,hδ',heq,hδ⟩ := hM.canonical hT hK₀ hdec hcont₁ hcont₂ hm₁ hm₂ hphase
  have hmod' : Iwasawa.Modulus δ dp := by
    intro t F hF
    have h' : δ t = ‖c₁ t * c₂ t‖₊ := by
      rw [heq]
      exact NNReal.eq (by simp)
    rw [h',hmod t F hF]
  have hp₀ (t : J) (ht : t ∈ P₀) : L₁.scalar t * L₂.scalar t = (δ t : ℂ) :=
    (congrArg₂ (· * ·) (hc₁' ⟨t,ht⟩) (hc₂' ⟨t,ht⟩)).trans (heq ⟨t,ht⟩)
  have hmove' (g k) : Iwasawa.project P₀ (i₀ ((W₁.action g).move k)) =
      Iwasawa.project P₀ (i₀ k * m₁ g) := (Iwasawa.project_eq _ _ |>.mpr (hmove g k)).symm
  have he := D₁.extends_of_full W₀ hd₀ hsize hfull
  have hl' (x n) := L₁.coordinate hclosed hK₀ hdec hcont₁ hc₁' hc₂ hπ₀ hτ.smooth hprod
    hchart hB₀.continuous.fst hkd₀ (R.cosets.lift n) (R.charts.lift n) x
  have hv₀ (x n) := L₂.coordinate hclosed hK₀ hdec hcont₂ hc₂' hc₂ hσ₀ hτ' hprod
    hchart hB₀.continuous.fst hkd₀ (R'.cosets.lift n) (R'.charts.lift n) x
  have htan : ∀ d ∈ Z₂, ∃ X, HasDerivAt (fun t ↦ T₁ (i₀ (d t))) X 0 :=
    fun d hd ↦ ⟨_,((hkd d hd).differentiable (by simp) 0).hasDerivAt⟩
  have der₁ := Extension.from_product hprod hchart R hB₀ hη hf hpr hσ.smooth
  have der₂ := Extension.from_product hprod hchart R' hB₀ hη hf hpr hπ.smooth
  have sp₁ := ht.splitting hT hB₀.continuous.fst hc₂ hdc₁
  have sp₂ := ht.splitting hT hB₀.continuous.fst hc₂ hdc₂
  have : LocallyCompactSpace P₀ := hδ'.closed.locallyCompactSpace
  have : SecondCountableTopology P₀ := Topology.IsInducing.secondCountableTopology
    (f := (Subtype.val : P₀ → J)) .subtypeVal
  have : SigmaCompactSpace P₀ := inferInstance
  have R₀ := hδ'.model hmod' dk₁ dj
  obtain ⟨a,hza,ha⟩ := Extension.extend R hY hker hA₀ hB₀ hη hf hm hi hpr R₀ hM D₁ he hc₂ hT
    L₁ hl hc₁' hθ₁ sp₁ der₁ hdir htan hm₁ hcont₁ hs₁
  obtain ⟨b,hzb,hb⟩ := Extension.extend R' hY hker hA₀ hB₀ hη hf hm hi hpr R₀ hM D₁ he hc₂ hT
    L₂ hr' hc₂' hθ₂ sp₂ der₂ hdir htan hm₂ hcont₂ hs₂
  have hm' (s : P₀.comap i₀) :
      Extension.restriction i₀ c₁ s * Extension.restriction i₀ c₂ s = 1 := by
    change c₁ ⟨i₀ s.val,s.prop⟩ * c₂ ⟨i₀ s.val,s.prop⟩ = _
    rw [← hc₁',← hc₂']
    simpa only [hδ'.one,NNReal.coe_one,Complex.ofReal_one] using hp₀ _ s.prop
  obtain ⟨hop,hop'⟩ := Extension.opposite hδ'.closed hδ'.compact hcont₁ hm' hs₁ hs₂
  refine ⟨a,b,hza,hzb,ha,hb,?_⟩
  exact principal_forms R R' hY hA₀ hB₀ hη hf hm hi hpr R₀ hM h₀ hc₁ hc₂ D₁ he hT hK hδ
    L₁ L₂ hp₀ hθ₁ hθ₂ hχ₁ hχ₂ hπ₀ hσ₀ hl hr' hl' hv₀ ha hb hop hop' hL hR hmove' hw₀ hd hd'
    hρ hinv hA' hι hc hU hB hj hv hdj hdv h₁ h₂ hj' hv' hA hD C₁ hY₁ hw hw' hT₁ hT₂
    hP g ch hp hn hσ hπ hs hr Λ d h hβ

end Compact
end BMSZ.Analysis.OpenCell

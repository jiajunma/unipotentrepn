import CombUnipotent.Analysis.OpenCellCompactTargetSource

/-! # Integral presentation and compact source with the induced dual pairing -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open Closure Induction Induction.Packing Kernel

variable {G H X E F W U V D : Type*} [Group G] [Group H]
  [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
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
  [IsFiniteMeasure ν] [SigmaFinite μ] [MeasurableMul₂ G] [MeasurableInv G]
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
  [PolynormableSpace ℂ F'] [FirstCountableTopology F'] [T2Space F'] [CompleteSpace F']
  [AddCommGroup V'] [Module ℂ V'] [TopologicalSpace V'] [IsTopologicalAddGroup V']
  [FirstCountableTopology E]
  {S' : G → Pairing F' V'}
  {τ : H → F' →L[ℂ] F'} {a : F →L[ℂ] F'} {b : V →L[ℂ] V'}

variable {K₁ : Type*} [TopologicalSpace K₁] [CompactSpace K₁] [MeasurableSpace K₁]
  [OpensMeasurableSpace K₁] {dk₁ : Measure K₁} {W₁ : View dk₁ S'}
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

variable {Ω : Type*} [TopologicalSpace Ω] [T2Space Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  [IsFiniteMeasure dk₁] [dk₁.IsOpenPosMeasure]
  {τ' : H → V' →L[ℂ] V'}

open RootDensity
variable {s₁ s₂ o : Signature} {κ₀ : ℕ} {ν₀ β : ℝ} {α : Type*}


set_option maxHeartbeats 4500000 in
theorem present_target_7_5
    (R : MatrixData K Y ds θ r₀ C F₀ I₀ X₀ Z₁)
    (R' : MatrixData L Y ds θ' r₀ C'₁ F₀ I₀ X₀ Z₁)
    (hY : Stabilizers Y i₁ ι)
    (hA₀ : IsProperMap (graph A₀)) (hB₀ : IsProperMap (graph B₀))
    (hη : Continuous η) (hf : IsCompact (η.ker : Set S₀))
    (hm : Continuous m) (hi : Continuous i) (hpr : Continuous pr)
    {δ : ℝ} (hθ : ∀ s, θ s * θ' s = ↑(|(Gram.restriction Y.l (B₀ (η s))).det| ^ δ))
    (R₁ : Principal M.value a W₁.left C τ)
    (R₂ : Principal N.value b W₁.dual C'₁ τ')
    (O : OpenOrbit Ω dk₁ ν μ W₁.left W₁.dual
      (restrict m i R₁.value) (restrict m i R₂.value))
    {T₀ : G → F' → F'}
    (hT : ∀ g x k, W₁.left (T₀ g x) k = W₁.ρ g k * W₁.left x ((W₁.action g).move k))
    (ht : ∀ g x y, R₁.value (T₀ g x) y = χ g * R₁.value x (m g⁻¹ * y))
    (ha : ∀ h x y, (∫ k, W₁.left (τ h x) k * W₁.dual y k ∂dk₁) =
      ∫ k, W₁.left x k * W₁.dual (τ' h⁻¹ y) k ∂dk₁)
    (hχ : ∀ g, χ g * χ g = 1)
    (hd : ∀ w, Continuous fun g ↦ M.δ g w) (hd' : ∀ w, Continuous fun g ↦ N.δ g w)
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
    (hτ : Regular i Z τ)
    (hr : ∀ x, Continuous fun g ↦ ρ g x)
    (Λ : GrowthInput μ dk₁ W₁ s₁ s₂ o κ₀ ν₀)
    (d : RadialPolynomial.Geometry Λ.T.coord α)
    (h : QuotientDual.Bounded d s₁.kind.mult β Λ.Ξ ρ B)
    (hβ : 2*|ν₀| - κ₀ - s₁.kind.mult < β) :
    ∃ π : G →* (F' →L[ℂ] F'), (∀ g x, π g x = T₀ g x) ∧
      (∀ g x y, S' g x y = S' 1 (π g x) y) ∧
      (∀ x y, S' 1 x y = ∫ k, W₁.left x k * W₁.dual y k ∂dk₁) ∧
      IntegralTests.Presents μ A (S' 1) π τ M.target ∧
    ∃ B₁ : Pairing (fixed M.δ) (fixed N.δ),
      (∀ x y, B₁ x y = ∫ k, B (K.ev k x) (L.ev k y) ∂ν) ∧
      CompactSource ν i M.target N.target B₁ := by
  obtain ⟨π,hπ',e,u,P⟩ := presents_7_5 R R' hY hA₀ hB₀ hη hf hm hi hpr hθ R₁ R₂ O hT ht ha hχ hd hd'
    hρ hinv hA' hι hc hU hB hj hv hdj hdv h₁ h₂ hj' hv' hA hD C₁ hY₁ hw hw' hT₁ hT₂
    hP g ch hp hn hσ hπ hs hτ hr Λ d h hβ
  refine ⟨π,hπ',e,u,P,?_⟩
  have hmeas (x y) : Measurable fun g ↦ A g x y := by
    simp only [hA',hB]
    exact (continuous_const.inner (j.continuous.comp (hr x))).measurable
  obtain ⟨p,q,u,D₁⟩ := Λ.data (a := a) (b := b) d h hβ hA' hmeas
  have hL : ∀ᵐ k ∂dk₁, ∃ y c, ∀ f, W₁.left f k = c * R₁.value f y := by
    filter_upwards [O.representatives] with k hk
    obtain ⟨z,c,d,h,_⟩ := hk
    exact ⟨point m i z,c,h⟩
  have hR : ∀ᵐ k ∂dk₁, ∃ y c, ∀ f, W₁.dual f k = c * R₂.value f y := by
    filter_upwards [O.representatives] with k hk
    obtain ⟨z,c,d,_,h⟩ := hk
    exact ⟨point m i z,d,h⟩
  have h1 := R₁.equivariant hL (σ := M.L)
    (fun g f y ↦ by rw [M.rightF,R.right])
  have h' := R₂.equivariant hR (σ := N.L)
    (fun g f y ↦ by rw [N.rightF,R'.right])
  have hb (k g f y) : S' g (τ k f) (b y) = S' g f (b (N.L k⁻¹ y)) := by
    rw [h',adjoint_full hT (R₁.commute hL ht) ha]
  have c : Comparison K L μ ν B A (pull a b S') := by
    refine ⟨hχ,?_,hd,hd',fun x y h g ↦ ?_,fun g x y ↦ ?_,fun f w ↦ ?_⟩
    · simp_rw [hB]
      exact (v.continuous.comp continuous_snd).inner (j.continuous.comp continuous_fst)
    · rw [hρ,hinv,h₂]
    · rw [hA',h₂]
    · filter_upwards with g
      change S' g (a f) (b w) = _
      rw [scalar_cell O hT ht]
      simp only [R₁.extension,R₂.extension,sectionPair,Picture.restrict,R.left,
        R'.left,R.base,R'.base,inv_inv]
  obtain ⟨_,_,_,⟨I⟩⟩ := D₁.integrals.2
  have ha' (g h x y) : pull a b S' h (M.L g x) y = pull a b S' h x (N.L g⁻¹ y) := by
    change S' h (a (M.L g x)) (b y) = S' h (a x) (b (N.L g⁻¹ y))
    rw [h1,hb]
  exact ⟨_,c.compact.formula ν,target_source c I ha' R R' hY hA₀ hB₀ hη hf hm hi hpr hθ
    hι hc hU hB hj hv hdj hdv h₁ h₂ hj' hv' hA hD C₁ hY₁ hw hw' hT₁ hT₂
    hP g ch hp hn hσ hπ hs⟩

end Compact
end BMSZ.Analysis.OpenCell

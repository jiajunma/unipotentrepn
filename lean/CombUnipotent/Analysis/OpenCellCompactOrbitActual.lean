import CombUnipotent.Analysis.OpenCellCompactOrbitSections

/-! # Theorem 7.5 from blocks, ordinary flag data and scalar section inputs -/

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
  [PolynormableSpace ℂ F'] [FirstCountableTopology F'] [T2Space F'] [CompleteSpace F']
  [AddCommGroup V'] [Module ℂ V'] [UniformSpace V'] [IsUniformAddGroup V']
  [PolynormableSpace ℂ V'] [FirstCountableTopology V'] [CompleteSpace V']
  [FirstCountableTopology E]
  {S' : G → Pairing F' V'}
  {a : F →L[ℂ] F'} {b : V →L[ℂ] V'}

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

variable {Ω : Type*} [TopologicalSpace Ω] [T2Space Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  [IsFiniteMeasure dk₁] [dk₁.IsOpenPosMeasure]

open RootDensity
variable {s₁ s₂ o : Signature} {κ₀ : ℕ} {ν₀ β : ℝ} {α : Type*}


variable {J : Type*} [Group J] [Group K₁] [IsTopologicalGroup K₁]
  [SecondCountableTopology K₁] [dk₁.IsMulRightInvariant]
  {π₀ : J →* (F' →L[ℂ] F')} {σ₀ : J →* (V' →L[ℂ] V')}
  {i₀ : K₁ →* J} {m₁ : G →* J} {m₂ : H →* J}
variable [TopologicalSpace J] [IsTopologicalGroup J] [T2Space K₁] [dk₁.IsMulLeftInvariant]
  {P₀ : Subgroup J} {p : J → Ω} {δ₀ : J → ℝ≥0}
  {T₁ : J →* ((U₀ × D₀) →L[ℝ] (U₀ × D₀))} {I₁ : Type*}
  {f : F' → H → ℂ} {f' : V' → H → ℂ}

set_option maxHeartbeats 4800000 in
theorem orbit_7_5
    (R : MatrixData K Y ds θ r₀ C F₀ I₀ X₀ Z₁)
    (R' : MatrixData L Y ds θ' r₀ C'₁ F₀ I₀ X₀ Z₁)
    (hY : Stabilizers Y i₁ ι)
    (hA₀ : IsProperMap (graph A₀)) (hB₀ : IsProperMap (graph B₀))
    (hη : Continuous η) (hf : IsCompact (η.ker : Set S₀))
    (hm : Continuous m) (hi : Continuous i) (hpr : Continuous pr)
    (O : OrbitModel P₀ p i₀ δ₀ dk₁)
    (hM : Diagonal Y P₀ T₁ m₁ m₂)
    (h₀ : Continuous i₁) (hc₁ : Continuous m₁) (hc₂ : Continuous m₂)
    (D₁ : Diagonal.Forms Y T₁ I₁) (he : D₁.Extends)
    (hT : Continuous T₁) (hK : Diagonal.Components i₀ T₁)
    {δ : ℝ} (hδ : ∀ t ∈ P₀, (δ₀ t : ℝ) = |LinearMap.det (planeEnd Y T₁ t)| ^ δ)
    (L₁ : Values P₀ i₀ m₂ W₁.left f) (L₂ : Values P₀ i₀ m₂ W₁.dual f')
    (hp₀ : ∀ t ∈ P₀, L₁.scalar t * L₂.scalar t = (δ₀ t : ℂ))
    (hθ₁ : ∀ s, L₁.scalar (m₂ (η s)) = θ s) (hθ₂ : ∀ s, L₂.scalar (m₂ (η s)) = θ' s)
    (hχ₁ : ∀ g, L₁.scalar (m₁ g * m₂ (m g)) = χ g)
    (hχ₂ : ∀ g, L₂.scalar (m₁ g * m₂ (m g)) = χ g)
    (hπ₀ : ∀ g x t, L₁.value (π₀ g x) t = L₁.value x (t*g))
    (hσ₀ : ∀ g x t, L₂.value (σ₀ g x) t = L₂.value x (t*g))
    (hl : Function.Injective L₁.value) (hr' : Function.Injective L₂.value)
    (hl' : ∀ x n, ContDiff ℝ ∞ (fun z ↦ f x (C.lift n z)))
    (hv₀ : ∀ x n, ContDiff ℝ ∞ (fun z ↦ f' x (C'₁.lift n z)))
    (hex₁ : ∀ x y, f (a x) y = M.value x y) (hex₂ : ∀ x y, f' (b x) y = N.value x y)
    (hop : Opposite W₁.left W₁.dual) (hop' : Opposite W₁.dual W₁.left)
    (hL : ∀ x, Continuous fun k ↦ π₀ (i₀ k) x)
    (hR : ∀ y, Continuous fun k ↦ σ₀ (i₀ k) y)
    (hmove : ∀ g k, p (i₀ ((W₁.action g).move k)) = p (i₀ k * m₁ g))
    (hw₀ : ∀ g k, W₁.ρ g k = L₁.scalar (i₀ k * m₁ g * (i₀ ((W₁.action g).move k))⁻¹))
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
    (hτ : Regular i Z (π₀ ∘ m₂))
    (hr : ∀ x, Continuous fun g ↦ ρ g x)
    (Λ : GrowthInput μ dk₁ W₁ s₁ s₂ o κ₀ ν₀)
    (d : RadialPolynomial.Geometry Λ.T.coord α)
    (h : QuotientDual.Bounded d s₁.kind.mult β Λ.Ξ ρ B)
    (hβ : 2*|ν₀| - κ₀ - s₁.kind.mult < β) :
    (∀ g x y, S' g x y = S' 1 (π₀ (m₁ g) x) y) ∧
    (∀ x y, S' 1 x y = ∫ k, W₁.left x k * W₁.dual y k ∂dk₁) ∧
    CompactSource dk₁ i₀ π₀ σ₀ (S' 1) ∧
    IntegralTests.Presents μ A (S' 1) (π₀ ∘ m₁) (π₀ ∘ m₂) M.target ∧
    ∃ c : ℝ≥0, 0 < c ∧ ∃ B₁ : Pairing (fixed M.δ) (fixed N.δ),
      (∀ x y, B₁ x y = ∫ k, B (K.ev k x) (L.ev k y) ∂c • ν) ∧
      CompactSource (c • ν) i M.target N.target B₁ := by
  have : WeaklyLocallyCompactSpace G := Packing.locallyCompact hA₀
  obtain ⟨c,hc₀,⟨orbit⟩⟩ := Diagonal.open_orbit O hM hY h₀ hc₁ hc₂ hi D₁ he hT hK hδ
    L₁ L₂ hp₀ ν μ
  have : (c • ν).IsOpenPosMeasure :=
    ν.isOpenPosMeasure_smul (c := c) (ENNReal.coe_ne_zero.mpr hc₀.ne')
  have : (c • ν).IsInvInvariant :=
    ⟨(Measure.map_smul c measurable_inv.aemeasurable).trans (congrArg (c • ·) ν.inv_eq_self)⟩
  have hD₀ := double_of_modulus hM hδ
  have hθ (s : S₀) : θ s * θ' s = ↑(|(Gram.restriction Y.l (B₀ (η s))).det| ^ δ) := by
    rw [← hθ₁,← hθ₂]
    exact hM.small_product hδ hp₀ s
  have hχ (g) : χ g * χ g = 1 := by
    conv_lhs => lhs; rw [← hχ₁]
    rw [← hχ₂,hp₀ _ (hM.diagonal _),hD₀.unit,NNReal.coe_one,Complex.ofReal_one]
  have ht (g x k) : W₁.left (π₀ (m₁ g) x) k = W₁.ρ g k * W₁.left x ((W₁.action g).move k) := by
    rw [hw₀]
    exact L₁.translate O hπ₀ (hmove g k) x
  have hF := L₁.ambient L₂ O hp₀ hπ₀ hσ₀ hop hop' hL hR
  let R₁ := L₁.principal R.cosets hM.small hθ₁ hπ₀ hl hl' hex₁ O
  let R₂ := L₂.principal R'.cosets hM.small hθ₂ hσ₀ hr' hv₀ hex₂ O
  obtain ⟨hs₁,hs₂,hs₃,hs₄,hs₅⟩ := ambient_7_5 R R' hY hA₀ hB₀ hη hf hm hi hpr hθ hF R₁ R₂
    orbit ht (L₁.middle hD₀ hχ₁ hπ₀) hχ hd hd' hρ hinv hA' hι hc hU hB hj hv hdj hdv h₁ h₂
    hj' hv' hA hD C₁ hY₁ hw hw' hT₁ hT₂ hP g (ch.smul hc₀) hp hn hσ hπ hs hτ hr Λ d h hβ
  exact ⟨hs₁,hs₂,hs₃,hs₄,c,hc₀,hs₅⟩

end Compact
end BMSZ.Analysis.OpenCell
